{-# LANGUAGE CPP #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{- |
Module      : SAWCore.Console
Description : Console messages and error printing infrastructure
License     : BSD3
Maintainer  : saw@galois.com
Stability   : provisional

This module contains the interface and infrastructure for printing
messages to the console at the SAWCore level.

The printing interface is, necessarily, stateful, so for SAWCore it's
implemented with the state in the `SharedContext`.

This is intended to be the same interface as "SAWSupport.Console",
except that each function takes an additional `SharedContext`
argument.

It is intended to be imported unqualified and the naming is meant to
reflect that.

However, just as the original version of that design didn't quite
survive contact with the enemy, doing the full implementation at this
level has resulted in some other changes.

To wit:

* This implementation supports both printing errors immediately and
  collecting them for retrieval.
  Printing mode is the default, because that way messages don't get
  lost entirely if not explicitly collected.
  Use `scPrintMessages` and `scCollectMessages` to switch modes.
  In collection mode, use `scGetCollectedMessages` to retrieve
  messages for dispatch, and `scGetConsoleTraceFlag` to retrieve
  whether a stack trace has been requested.
  These calls both clear the corresponding state for further work.

* At the SAWCore level, we don't support the @*X@ forms to insert the
  current execution position.
  At this level we don't have such a thing, and trying to set up a
  callback scheme to get it from higher-level clients that have it
  makes a mess.
  (Here we run in `IO`, so we have no access to state in higher-level
  monads.
  We'd have to demand that the higher-level code store this
  information specifically in an `IORef` and close the `IORef` handle
  in with the callback, or just use the `IORef` as the access
  mechanism directly, which is not what existing higher-level code has
  or wants.)
  Higher-level implementations of the interface can still support the
  @*X@ forms by fetching the current execution position before calling
  down here, or by using the internal functions described in the
  following bullet.

* Ten extra functions are exported for use of higher-level
  implementations that are using collection mode and want to avoid
  inserting the current execution position until after the messages are
  retrieved.
  These are `consoleInternalErrX`, `consoleInternalErrDX`, etc.
  These functions are prefixed with `consoleInternal` to hopefully
  indicate that they aren't intended for general use.
  They are functionally the same as the unsupported `*X` functions,
  except that they only work in collection mode and aren't intended for
  direct use by general code.
  They will panic in printing mode.

* Two extra functions are exported for use of higher-level
  implementations that want to produce a stack trace.
  `consoleInternalRequestTrace` sets an internal flag that remembers a
  stack trace was requested.
  This flag is not used here but carried here so higher-level
  implementations don't need their own state.
  (Use `scGetConsoleTraceFlag` to return and clear the flag.
  It works in both collecting and printing modes.)
  `consoleInternalHardFail`, meanwhile, is like `checkFail` except
  fails immediately and unconditionally.
  These functions are prefixed with `internal` to hopefully indicate
  that they aren't intended for general use.
  The idea is that a higher-level `errX` and `errDX` that trigger
  stack traces (per the original plans) can be implemented like this:

  @
     import qualified SAWCore.Console as SCCons
     errX msg = do
         sc <- getSharedContext
         pos <- getCurrentExecPosition
         liftIO $ SCCons.errDP sc pos msg
         -- Clear the trace flag in case already set
         _ <- liftIO $ SCCons.scGetConsoleTraceFlag
         <generate-and-print-stack-trace>
         liftIO $ SCCons.consoleInternalHardFail sc
     errDX msg = do
         sc <- getSharedContext
         pos <- getCurrentExecPosition
         liftIO $ SCCons.errDP sc pos msg
         liftIO $ SCCons.consoleInternalRequestTrace
     checkFail = do
         sc <- getSharedContext
         trace <- liftIO $ SCCons.scGetConsoleTraceFlag
         when (trace == SCCons.WantTrace) $
             <generate-and-print-stack-trace>
         liftIO $ SCCons.checkFail sc
  @

  Observe that we must use `errDP` in @errX@ to have the stack trace
  print /after/ the error message.
  That in turn requires access to a hard-fail entry point, not just
  `checkFail`, because in Haskell functions that always throw have a
  different type from those that might throw.
  Note that trying to have this code use a callback to retrieve a
  stack trace has the same problems as trying to use a callback to
  retrieve a position, except more so.
  Also note that while currently it's possible to request a stack
  trace by throwing @Fatal True@, that's a hack, only works in some
  contexts due to exception handling bogosity, and not the way we want
  things to work in the long run. For simplicity and robustness we want
  all prints to happen before throwing.

  The version that uses `consoleInternalErrDX` instead looks like this:

  @
     import qualified SAWCore.Console as SCCons
     errX msg = do
         sc <- getSharedContext
         liftIO $ SCCons.consoleInternalErrDX sc msg
         liftIO $ SCCons.consoleInternalRequestTrace
         liftIO $ SCCons.consoleInternalHardFail sc
     errDX msg = do
         sc <- getSharedContext
         liftIO $ SCCons.consoleInternalErrDX sc msg
         liftIO $ SCCons.consoleInternalRequestTrace
     checkFail = do
         sc <- getSharedContext
         liftIO $ SCCons.checkFail sc
  @

  Note that `consoleInternalErrX` and `consoleInternalErrDX` do /not/ ask for a trace
  themselves; the caller should do that.

* `progressStep` got renamed to `progressPhase` because everything
   besides its name talks about phases rather than steps.

* There are two new operations in the progress message interface:
  `progressSuspend` and `progressResume`.
  Implementing the progress message interface for real revealed that,
  while providing `progressInterim` to print additional messages that
  are part of the progress reporting, it may also be necessary to
  print messages that are /not/ part of the progress reporting.
  In cases where the progress reporting and "real" messages are going
  to the same output, inserting other messages will garble it.
  Therefore, `progressSuspend` and `progressResume` should be used
  around other prints when progress reporting is in effect.
  Note that the other console printing functions here do this
  automatically.
  Probably, there should not be other prints that don't come here;
  however, because of the large number of libraries SAW sits on top
  of, most of which don't really have any real printing hygiene, it's
  difficult to ensure that.
  If these end up unused in the long term, they can be removed.

* I believe the intent of the string arguments to `progressStart` and
  `progressPhase` was to set separate strings that would be both part
  of the printing.
  However, I apparently never wrote down what the argument to
  `progressStart` was supposed to be, so I'm not sure; it's reasonable
  to interpret it as being intended to be the initial phase string.
  Currently the initial/default phase is "Working", and the string
  passed to `progressStart` is a prefix across the whole session,
  which this code remembers so the caller doesn't have to pass it
  around.
  (Similarly, the reason `progressPhase` and `progressAmount` are
  separate calls is to avoid making client code pass the phase names
  around.)

To be explicitly clear: SAWCore-level code should be able to use these
functions, or at least the ones intended for external use, regardless
of which mode is in play.
Higher-level code should be sure to set the desired mode when creating
a `SharedContext`, and if using collecting mode, attend to retrieving
and dispatching the collected messages at reasonable points.
In general, the SAWScript interpreter will be using printing mode and
the remote API client will be using collecting mode, but that may
prove to not be universally true, plus there are other cases.

-}

module SAWCore.Console (
    -- * Mode operations
    ConsolePositionHook(..),
    ConsoleTraceRequest(..),
    scPrintMessages,
    scCollectMessages,
    scGetCollectedMessages,
    scGetConsoleTraceFlag,

    -- * Progress reporting
    progressStart,
    progressPhase,
    progressAmount,
    progressInterim,
    progressInterim',
    progressSuspend,
    progressResume,
    progressEnd,

    -- * Error functions that throw immediately
    errN,
    errP,
    -- * Deferred error functions that don't throw until `checkFail`
    errDN,
    errDP,
    -- * Warnings
    warnN,
    warnP,
    -- * Notices
    noteN,
    noteP,
    -- * Comments (second and subsequent lines of messages)
    commentN,
    commentP,
    -- * Variants that take preprocessor docs instead of `Text`
    errN',
    errP',
    errDN',
    errDP',
    warnN',
    warnP',
    noteN',
    noteP',
    commentN',
    commentP',

    -- * Complain about an unimplemented code path
    unimplemented,

    -- * Check for a deferred error
    checkFail,

    -- * Semi-internal functions for use by higher-level console modules
    consoleInternalErrX,
    consoleInternalErrDX,
    consoleInternalWarnX,
    consoleInternalNoteX,
    consoleInternalCommentX,
    consoleInternalErrX',
    consoleInternalErrDX',
    consoleInternalWarnX',
    consoleInternalNoteX',
    consoleInternalCommentX',
    consoleInternalRequestTrace,
    consoleInternalHardFail
  )
  where

import Prelude hiding (fail)

import Control.Monad (when)
import Control.Exception (throwIO)
import qualified Data.Text as Text
import Data.Text (Text)
import qualified Data.Text.IO as TextIO
import qualified Data.IORef as IORef
import Data.IORef (IORef)
import qualified Data.Time.Clock as Clock
import qualified System.IO as IO

import SAWSupport.PanicSupport (HasCallStack)
import SAWSupport.Position
import qualified SAWSupport.Pretty as PPS
import qualified SAWSupport.ConsoleSupport as Supp

import SAWCore.Panic
import SAWCore.SharedTerm (SharedContext, IsMetadata(..), scGetData, scGetPPOpts)


------------------------------------------------------------
-- Timing support

-- | Type for a timestamp
type Time = Clock.UTCTime

-- | Subtract two timestamps and return in seconds.
difftime :: Time -> Time -> Int
difftime a b = truncate $ Clock.nominalDiffTimeToSeconds $ Clock.diffUTCTime a b


------------------------------------------------------------
-- Types

-- | Type for noting that the current execution position still needs
--   to be added to a message.
--
--   A message can be issued with any of the following:
--
--   * No position; we store `MsgIsReady`.
--
--   * Some specific position in some position type. We print the
--     position type to text and prepend it to the message text, then
--     store `MsgIsReady`.
--
--   * In collecting mode only, a placeholder for the current
--     execution position; we store `MsgNeedsPos`. The real execution
--     position is inserted by client code after the accumulated
--     messages are retrieved with `getCollectedMessages`. The
--     eventual goal is for the remote API to return `MsgNeedsPos`
--     back to the remote client in some form so it can print /its/
--     execution position.
--
--   There's an implicit assumption that any `checkFail` will happen
--   before anything about the current execution position materially
--   changes; that is, `checkFail` will happen by the end of the
--   current operation and not in some later one. Therefore, we can
--   apply the (same) current execution position to all deferred
--   messages after failing rather than when the errors involved are
--   posted.
--
data ConsolePositionHook = MsgIsReady | MsgNeedsPos

-- | Type for a (queued) message.
--
--   We insert "Error:" (or "Warning:", etc.) into the text before
--   queueing the message, and also insert the position if we have it,
--   and failures are tracked with the failure flag, so we don't need
--   metadata beyond the `ConsolePositionHook`.
--
type Message = (ConsolePositionHook, Text)

-- | Type for the main part of the console state.
--
--   The console can be in one of two major states:
--      - Running on a terminal and printing on the fly
--      - Running without a terminal and collecting messages to be
--        sent back on completion.
--
--   The first is used when executing under SAWScript; the second
--   while executing under the remote API. In order to make sure no
--   messages accidentally get sent to the terminal, we start up in
--   collection mode. If switched into terminal mode, we empty out
--   all messages already accumulated.
--
--   Errors, warnings, notes, and comments are printed or queued.
--
--   In collect mode, progress messages are ignored. At some future
--   point we might add some kind of callback to allow posting them
--   back asynchronously from the remote API server.
--
data MajorMode = Collect [Message] | Print

-- | Type for the failure flag. This is just a boolean, but giving it
--   its own constructors makes the logic easier to follow.
data FailureState = NotFailedYet | Failed
  deriving Eq

-- | Type for a stack trace request. This is also just a boolean, but
--   giving its own constructors makes the logic easier to follow.
--
--   The eventual goal is for the remote API to return the stack trace
--   request back to the client in some form so it can print /its/
--   stack trace.
--
--   There's an implicit assumption that any `checkFail`, or at least
--   any where `ExecutionPosition` is involved, will happen before
--   anything about the generated stack trace materially changes; that
--   is, `checkFail` will happen by the end of the current operation
--   and not in some later one. Therefore, we generate one trace for
--   all errors, and generate it at `checkFail` time rather than when
--   the error involved is posted.
--
--   Note that we only issue traces for errors, not warnings or notices.
--
data ConsoleTraceRequest = NoTrace | WantTrace
  deriving Eq

-- | Type to refer to the terminal. `Nothing` means to use stdout.
type TerminalHandle = Maybe IO.Handle

-- | Type that keeps track of the progress system's printing state.
data ProgressState
    = NothingYet Time
    | HaveHandle Time TerminalHandle
    | Printing Time Int TerminalHandle

-- | Type that keeps track of progress data.
--
--   The fields are:
--
--   * subsystem
--   * current phase
--   * current item
--   * number of items if known
--
type ProgressInfo = (Text, Text, Maybe (Int, Maybe Int))

-- | Type for the full progress system state.
data Progress
    = NotRunning
    | Suspended ProgressState ProgressInfo
    | IsRunning ProgressState ProgressInfo

-- | The state for the console, kept in the `SharedContext` using
--   the `SharedContext`'s `TypedMap`.
--
--   The failure state is tracked in both modes. The delayed errors
--   (`errDP` etc) do not throw until a call to `checkFail`; at that
--   point, if a failure has been recorded, we clear the failure flag
--   and throw `Failure`, and otherwise do nothing. (We clear the
--   failure flag on the assumption that errors are not permanently
--   fatal and may only abort the current operation; e.g. the
--   SAWScript REPL catches `Failure` and continues. Only panics
--   exit. So further operations should start clean.)
--
--   Non-delayed errors throw `Failure` directly after printing or
--   queueing the message.
--
--   Call values of this type @state@ and the elements @state*@
--   because the more natural @cs@ should not be used at the same
--   time as the `SharedContext` @sc@.
--
data ConsoleState = ConsoleState {
    stateMode :: IORef MajorMode,
    stateFailure :: IORef FailureState,
    stateTrace :: IORef ConsoleTraceRequest,
    stateProgress :: IORef Progress
}


------------------------------------------------------------
-- Top-level state storage

instance IsMetadata ConsoleState where
    initMetadata = do
        mode <- IORef.newIORef (Collect [])
        failure <- IORef.newIORef NotFailedYet
        trace <- IORef.newIORef NoTrace
        progress <- IORef.newIORef NotRunning
        pure $ ConsoleState {
            stateMode = mode,
            stateFailure = failure,
            stateTrace = trace,
            stateProgress = progress
        }

getState :: SharedContext -> IO ConsoleState
getState sc = scGetData sc


------------------------------------------------------------
-- Printing

-- | Internal function to open the file we're going to print progress
--   messages to. If stdout is a tty, we'll use that, and return
--   `Nothing`. Otherwise we open @/dev/tty@, so we still (a) print
--   where the user can see it (this includes test runs) and (b) don't
--   embed the progress messages, which are timing dependent, in the
--   output where tests can choke on it.
--
openTerminal :: IO TerminalHandle
openTerminal = do
#if defined(mingw32_HOST_OS) || defined(__MINGW32__)
    let device = "CON:"
#else
    let device = "/dev/tty"
#endif
    -- If standard output is not a terminal, write to the terminal
    tty <- IO.hIsTerminalDevice IO.stdout
    if tty then
        -- use stdout
        pure Nothing
    else do
        h <- IO.openFile device IO.WriteMode
        pure $ Just h

-- | Internal function to print to a handle returned by
--   `openTerminal`.
thPutStr :: TerminalHandle -> Text -> IO ()
thPutStr th msg = case th of
    Nothing -> TextIO.putStr msg
    Just h -> TextIO.hPutStr h msg

-- | Internal function to print to a handle returned by
--   `openTerminal`.
thPutStrLn :: TerminalHandle -> Text -> IO ()
thPutStrLn th msg = case th of
    Nothing -> TextIO.putStrLn msg
    Just h -> TextIO.hPutStrLn h msg

-- | Print or collect an ordinary (non-progress) message. (Internal)
say :: SharedContext -> ConsolePositionHook -> Text -> IO ()
say sc pos' msg = do
    state <- getState sc
    let modeRef = stateMode state
    mode <- IORef.readIORef modeRef
    case mode of
        Collect msgs -> do
            let msgs' = (pos', msg) : msgs
            IORef.writeIORef modeRef $ Collect msgs'
        Print -> do
            msg' <- case pos' of
                MsgIsReady ->
                    pure msg
                MsgNeedsPos ->
                    panic "say" [
                        "Use of console*X while in printing mode",
                        "Original message:",
                        msg
                    ]
            withoutProgress sc $ TextIO.putStrLn msg'


------------------------------------------------------------
-- Mode control and client-facing mode ops

-- | Switch to printing (terminal) mode.
scPrintMessages :: SharedContext -> IO ()
scPrintMessages sc = do
    state <- getState sc
    let modeRef = stateMode state
    mode <- IORef.readIORef modeRef
    case mode of
        Collect msgs -> do
            -- First change the mode.
            IORef.writeIORef modeRef Print
            -- Now empty out any already-queued messages.
            let once (pos', msg) = say sc pos' msg
            mapM_ once $ reverse msgs
        Print{} ->
            pure ()

-- | Switch to message collection mode.
scCollectMessages :: SharedContext -> IO ()
scCollectMessages sc = do
    state <- getState sc
    let modeRef = stateMode state
    mode <- IORef.readIORef modeRef
    case mode of
        Collect _msgs ->
            -- Keep any already-queued messages
            pure ()
        Print{} -> do
            let mode' = Collect []
            IORef.writeIORef modeRef mode'

-- | Extract collected messages.
--
--   Note: we queue messages by consing a list so the newest message
--   is at the top. Reverse the list before returning it so the oldest
--   message comes first, as that's how users will expect the messages
--   to be delivered.
scGetCollectedMessages :: SharedContext -> IO [Message]
scGetCollectedMessages sc = do
    state <- getState sc
    let modeRef = stateMode state
    mode <- IORef.readIORef modeRef
    case mode of
        Collect msgs -> do
            -- Take the messages out
            let mode' = Collect []
            IORef.writeIORef modeRef mode'
            -- Return the messages
            pure $ reverse msgs
        Print{} ->
            pure []

-- | Extract the trace flag.
scGetConsoleTraceFlag :: SharedContext -> IO ConsoleTraceRequest
scGetConsoleTraceFlag sc = do
    state <- getState sc
    let traceRef = stateTrace state
    IORef.readIORef traceRef


------------------------------------------------------------
-- Progress messages

-- | Start the progress printing system. The argument is the print
--   prefix for the progress messages, which should probably be the
--   operation in progress, e.g. "llvm_verify".
--
--   The progress system remembers this so callers don't have to; it's
--   common for there to be multiple entry points into the same
--   internals.
--
progressStart :: SharedContext -> Text -> IO ()
progressStart sc op = do
    state <- getState sc

    let modeRef = stateMode state
    mode <- IORef.readIORef modeRef
    let isTerminalMode = case mode of
          Collect{} -> False
          Print{} -> True

    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
        NotRunning
          | isTerminalMode -> do
                now <- Clock.getCurrentTime
                let printstate = NothingYet now
                let info = (op, "Working", Nothing)
                IORef.writeIORef progressRef $ IsRunning printstate info
          | otherwise ->
                pure ()
        Suspended{} ->
            panic "progressStart" ["Already running (but suspended)!"]
        IsRunning{} ->
            panic "progressStart" ["Already running!"]

-- | Generate a progress print. Internal.
--
--   The form is <op>: <phase>: <amount>, e.g.
--      llvm_verify: Reticulating splines (23 of 955)
--
--   Print with a \r so as to only generate one line on the terminal
--   for all the updates. Also, append enough spaces to erase the
--   prior print if it's longer. XXX: this does not handle double-wide
--   (or combining) unicode code points, just counts the number of
--   characters.
--
progressPrint :: Time -> Int -> TerminalHandle -> ProgressInfo -> IO ProgressState
progressPrint now screenpos th (op, phase, amt) = do
    let msg = op <> ": " <> phase <> " " <> case amt of
          Nothing -> "? of ?"
          Just (n, Nothing) ->
              let n' = Text.pack $ show n in
              n' <> " of ??"
          Just (n, Just m) ->
              let n' = Text.pack $ show n in
              let m' = Text.pack $ show m in
              n' <> " of " <> m'
    let msglen = Text.length msg
        padding = if msglen < screenpos then screenpos - msglen else 0
        padstr = Text.replicate padding " "
        msg' = msg <> padstr <> "\r"
    thPutStr th msg'
    pure $ Printing now msglen th

-- | Poke the progress system. Print if it's time to print; otherwise
--   do nothing. Internal.
progressUpdate :: ProgressState -> ProgressInfo -> IO ProgressState
progressUpdate printstate info = do
    now <- Clock.getCurrentTime
    let perhapsStart startTime mbTh = do
            -- Don't print until ten seconds have elapsed.
            let sinceStart = difftime now startTime
            if sinceStart >= 10 then do
                th <- case mbTh of
                    Nothing -> openTerminal
                    Just th -> pure th
                progressPrint now 0 th info
            else
                pure printstate

    case printstate of
        NothingYet startTime -> perhapsStart startTime Nothing
        HaveHandle startTime th -> perhapsStart startTime (Just th)
        Printing lastTime screenpos th -> do
            -- Print once a second
            let sinceLast = difftime now lastTime
            if sinceLast > 0 then
                progressPrint now screenpos th info
            else
                pure $ Printing lastTime screenpos th

-- | Set the phase of the current operation. The prints have the form
--      <operation>: <phase> (n of m)
--
--   If you don't set a phase, the default/first phase is "Working".
--
progressPhase :: SharedContext -> Text -> IO ()
progressPhase sc phase = do
    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
        NotRunning -> pure ()
        Suspended{} -> panic "progressPhase" ["Progress system is suspended"]
        IsRunning printstate (op, _oldphase, amt) -> do
            let info' = (op, phase, amt)
            printstate' <- progressUpdate printstate info'
            IORef.writeIORef progressRef $ IsRunning printstate' info'

-- | Set how far along the current phase of the current operation is.
--   The arguments @n Nothing@ print as "n / ??"; the arguments
--   @n (Just m)@ print as "n / m".
--
--   The prints are throttled to one per second, so it isn't necessary
--   (within reason) to try to figure out how often to call this; just
--   call it.
--
progressAmount :: SharedContext -> Int -> Maybe Int -> IO ()
progressAmount sc n mm = do
    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
        NotRunning -> pure ()
        Suspended{} -> panic "progressAmount" ["Progress system is suspended"]
        IsRunning printstate (op, phase, _oldamt) -> do
            let info' = (op, phase, Just (n, mm))
            printstate' <- progressUpdate printstate info'
            IORef.writeIORef progressRef $ IsRunning printstate' info'

-- | Issue an interim message while the progress system is running.
--
--   The interim message is treated as part of the progress output, so
--   it's always printed to the terminal. It's also printed regardless
--   of whether the initial ten second timer has expired, or whether
--   it's been at least one second since the last print, so don't spam
--   these.
--
--   Takes care of clearing the transient input so the output isn't
--   garbled. We always blank the whole line to avoid complications
--   trying to figure out the length in case the message text we want
--   to print is multi-line, which it might reasonably be, especially
--   for the prettyprinter variant.
--
progressInterim :: SharedContext -> Text -> IO ()
progressInterim sc msg = do
    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
        NotRunning -> pure ()
        Suspended{} -> panic "progressInterim" ["Progress system is suspended"]
        IsRunning printstate info -> do
            (printstate', th) <- case printstate of
                 NothingYet startTime -> do
                     th <- openTerminal
                     pure (HaveHandle startTime th, th)
                 HaveHandle _startTime th ->
                     pure (printstate, th)
                 Printing lastTime screenpos th -> do
                     thPutStr th $ Text.replicate screenpos " " <> "\r"
                     pure (Printing lastTime 0 th, th)
            thPutStrLn th msg
            IORef.writeIORef progressRef $ IsRunning printstate' info

-- | Variant of `progressInterim` that takes a `PPS.Doc`.
progressInterim' :: SharedContext -> PPS.Doc -> IO ()
progressInterim' sc msg = do
    ppopts <- scGetPPOpts sc
    let msg' = PPS.renderText ppopts msg
    progressInterim sc msg'

-- | Suspend the progress system in order to use the terminal for
--   something else. Clears the current output.
--
--   Error and warning etc. prints will suspend and resume for you.
--   If you want to do other prints or console I/O, suspend and resume
--   explicitly. Otherwise the output's likely to be garbled. (Note
--   that probably you shouldn't be doing custom console I/O.)
--
progressSuspend :: SharedContext -> IO ()
progressSuspend sc = do
    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
        NotRunning{} -> pure ()
        Suspended{} -> panic "progressSuspend" ["Already suspended!"]
        IsRunning printstate info -> do
            printstate' <- case printstate of
                NothingYet{} -> pure printstate
                HaveHandle{} -> pure printstate
                Printing lastTime screenpos th -> do
                     thPutStr th $ Text.replicate screenpos " " <> "\r"
                     pure $ Printing lastTime 0 th
            IORef.writeIORef progressRef $ Suspended printstate' info

-- | Undo `progressSuspend`. Resets the printing timer.
progressResume :: SharedContext -> IO ()
progressResume sc = do
    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
        NotRunning{} -> pure ()
        Suspended printstate info -> do
            printstate' <- case printstate of
                NothingYet{} -> pure printstate
                HaveHandle{} -> pure printstate
                Printing _lastTime screenpos th -> do
                    now <- Clock.getCurrentTime
                    pure $ Printing now screenpos th
            IORef.writeIORef progressRef $ IsRunning printstate' info
        IsRunning{} ->
            panic "progressResume" ["Not suspended!"]

-- | Variant suspend/resume for internal use, with primitive printing
--   actions only that don't touch the progress state. Because we want
--   to suspend and resume for every error or warning print, so said
--   prints don't get embedded in the progress output, we need to not
--   croak if already suspended. We do need to clear the current
--   output. But we don't need to actually adjust the state while
--   doing the print, either.
--
withoutProgress :: SharedContext -> IO a -> IO a
withoutProgress sc action = do
    let clear printstate = case printstate of
            NothingYet{} -> pure printstate
            HaveHandle{} -> pure printstate
            Printing lastTime screenpos th -> do
                thPutStr th $ Text.replicate screenpos " " <> "\r"
                pure $ Printing lastTime 0 th

    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    progress' <- case progress of
        NotRunning{} -> pure progress
        Suspended printstate info -> do
            printstate' <- clear printstate
            pure $ Suspended printstate' info
        IsRunning printstate info -> do
            printstate' <- clear printstate
            pure $ Suspended printstate' info
    result <- action
    IORef.writeIORef progressRef progress'
    pure result

-- | Shut down the progress system.
--
--   It's important to actually do this because otherwise nothing will
--   close the file handle.
--
--   Note that while `progressStart` will panic if you try to start
--   when the system is already running, this and the other functions
--   do not panic if the progress system is /not/ running. This is
--   because the progress system does nothing at all if the console is
--   in message-collecting mode.
--
--   Calls to non-deferred error prints, a `checkFail` that fails, or
--   the semi-internal function `consoleInternalHardFail` will do this
--   for you.
--
progressEnd :: SharedContext -> IO ()
progressEnd sc = do
    let closeState printstate = do
            th <- case printstate of
                NothingYet _startTime -> pure Nothing
                HaveHandle _startTime th -> pure th
                Printing _lastTime 0 th -> pure th
                Printing _lastTime screenpos th -> do
                    thPutStr th $ Text.replicate screenpos " " <> "\r"
                    pure th
            case th of
                Nothing -> pure ()
                Just h -> IO.hClose h

    state <- getState sc
    let progressRef = stateProgress state
    progress <- IORef.readIORef progressRef
    case progress of
            NotRunning -> pure ()
            Suspended printstate _info ->
                -- Need to handle this case rather than panic in case
                -- someone suspends, then issues an error.
                closeState printstate
            IsRunning printstate _info -> do
                closeState printstate
    IORef.writeIORef progressRef NotRunning


------------------------------------------------------------
-- Failure and trace request handling

-- | Set the failure flag. (Internal)
fail :: SharedContext -> IO ()
fail sc = do
    failureRef <- stateFailure <$> getState sc
    IORef.writeIORef failureRef Failed

-- | Ask for a stack trace. (Exported, but not meant for general use.)
--
--   This is exported so higher-level implementations of @errDX@ and
--   @errX@ can request a stack trace.
--
consoleInternalRequestTrace :: SharedContext -> IO ()
consoleInternalRequestTrace sc = do
    traceRef <- stateTrace <$> getState sc
    IORef.writeIORef traceRef WantTrace

-- | Fail for real (by throwing `Failure`).
--
--   Exported for use by higher-level console implementations.
--
consoleInternalHardFail :: SharedContext -> IO a
consoleInternalHardFail sc = do
    state <- getState sc
    let failureRef = stateFailure state
    let traceRef = stateTrace state

    -- Shut off any pending progress printing
    progressEnd sc

    -- Check for a trace
    trace <- IORef.readIORef traceRef

    -- Clear both flags.
    IORef.writeIORef failureRef NotFailedYet
    IORef.writeIORef traceRef NoTrace

    -- For now use the existing stack trace mechanism that
    -- responds to `Supp.Fatal True`. That should be removed in favor
    -- of printing one from here. FUTURE
    throwIO (Supp.Fatal (trace == WantTrace))

-- | Check the failure flag and fail hard if it's been set.
checkFail :: SharedContext -> IO ()
checkFail sc = do
    state <- getState sc
    let failureRef = stateFailure state

    failure <- IORef.readIORef failureRef
    when (failure == Failed) $ consoleInternalHardFail sc


------------------------------------------------------------
-- Error/warning functions in `Text`

-- Common bits

addPos :: IsPosition pos => pos -> Text -> Text
addPos pos msg =
    let pos' = ppPosition pos in
    pos' <> ": " <> msg

-- Deferred errors

errDN :: SharedContext -> Text -> IO ()
errDN sc msg = do
    say sc MsgIsReady $ "Error: " <> msg
    fail sc

errDP :: IsPosition pos => SharedContext -> pos -> Text -> IO ()
errDP sc pos msg = do
    say sc MsgIsReady $ addPos pos $ "Error: " <> msg
    fail sc

consoleInternalErrDX :: SharedContext -> Text -> IO ()
consoleInternalErrDX sc msg = do
    say sc MsgNeedsPos $ "Error: " <> msg
    fail sc

-- Immediate errors

errN :: SharedContext -> Text -> IO a
errN sc msg = do
    say sc MsgIsReady $ "Error: " <> msg
    consoleInternalHardFail sc

errP :: IsPosition pos => SharedContext -> pos -> Text -> IO a
errP sc pos msg = do
    say sc MsgIsReady $ addPos pos $ "Error: " <> msg
    consoleInternalHardFail sc
    
consoleInternalErrX :: SharedContext -> Text -> IO a
consoleInternalErrX sc msg = do
    say sc MsgNeedsPos $ "Error: " <> msg
    consoleInternalHardFail sc

-- Warnings

warnN :: SharedContext -> Text -> IO ()
warnN sc msg = say sc MsgIsReady $ "Warning: " <> msg

warnP :: IsPosition pos => SharedContext -> pos -> Text -> IO ()
warnP sc pos msg = say sc MsgIsReady $ addPos pos $ "Warning: " <> msg

consoleInternalWarnX :: SharedContext -> Text -> IO ()
consoleInternalWarnX sc msg = say sc MsgNeedsPos $ "Warning: " <> msg

-- Notices

-- XXX: it is probably good to insert "Notice:" as I'd planned...
-- XXX: but not quite yet: it creates a huge test footprint.

noteN :: SharedContext -> Text -> IO ()
noteN sc msg = say sc MsgIsReady $ "Note: " <> msg

noteP :: SharedContext -> IsPosition pos => pos -> Text -> IO ()
noteP sc pos msg = say sc MsgIsReady $ addPos pos $ "Note: " <> msg

consoleInternalNoteX :: SharedContext -> Text -> IO ()
consoleInternalNoteX sc msg = say sc MsgNeedsPos $ "Note: " <> msg

-- Comments

commentN :: SharedContext -> Text -> IO ()
commentN sc msg = say sc MsgIsReady msg

commentP :: IsPosition pos => SharedContext -> pos -> Text -> IO ()
commentP sc pos msg = say sc MsgIsReady $ addPos pos msg

consoleInternalCommentX :: SharedContext -> Text -> IO ()
consoleInternalCommentX sc msg = say sc MsgNeedsPos msg


------------------------------------------------------------
-- Error/warning functions taking `PPS.Doc`

-- These just dispatch to the `Text` versions after rendering the doc.
-- Remember, the reason we provide these variants is to avoid needing
-- the horizontal and vertical space to do the render call at the
-- error call site. (And because trying to be polymorphic over string
-- representations makes a mess.)

-- XXX: ideally these should insert the "Error:" (or "Warning:" or
-- "Note:") prefix /before/ rendering so that the render takes their
-- width into account. Also, it is probably a good idea to indent
-- second and subsequent lines of a long message in order to make long
-- messages visually distinct.

render :: SharedContext -> PPS.Doc -> IO Text
render sc msg = do
    ppopts <- scGetPPOpts sc
    pure $ PPS.renderText ppopts msg

errDN' :: SharedContext -> PPS.Doc -> IO ()
errDN' sc msg = errDN sc =<< render sc msg

errDP' :: IsPosition pos => SharedContext -> pos -> PPS.Doc -> IO ()
errDP' sc pos msg = errDP sc pos =<< render sc msg

consoleInternalErrDX' :: SharedContext -> PPS.Doc -> IO ()
consoleInternalErrDX' sc msg = consoleInternalErrDX sc =<< render sc msg

errN' :: SharedContext -> PPS.Doc -> IO a
errN' sc msg = errN sc =<< render sc msg
   
errP' :: SharedContext -> IsPosition pos => pos -> PPS.Doc -> IO a
errP' sc pos msg = errP sc pos =<< render sc msg

consoleInternalErrX' :: SharedContext -> PPS.Doc -> IO a
consoleInternalErrX' sc msg = consoleInternalErrX sc =<< render sc msg

warnN' :: SharedContext -> PPS.Doc -> IO ()
warnN' sc msg = warnN sc =<< render sc msg

warnP' :: SharedContext -> IsPosition pos => pos -> PPS.Doc -> IO ()
warnP' sc pos msg = warnP sc pos =<< render sc msg

consoleInternalWarnX' :: SharedContext -> PPS.Doc -> IO ()
consoleInternalWarnX' sc msg = consoleInternalWarnX sc =<< render sc msg

noteN' :: SharedContext -> PPS.Doc -> IO ()
noteN' sc msg = noteN sc =<< render sc msg

noteP' :: IsPosition pos => SharedContext -> pos -> PPS.Doc -> IO ()
noteP' sc pos msg = noteP sc pos =<< render sc msg

consoleInternalNoteX' :: SharedContext -> PPS.Doc -> IO ()
consoleInternalNoteX' sc msg = consoleInternalNoteX sc =<< render sc msg

commentN' :: SharedContext -> PPS.Doc -> IO ()
commentN' sc msg = commentN sc =<< render sc msg

commentP' :: IsPosition pos => SharedContext -> pos -> PPS.Doc -> IO ()
commentP' sc pos msg = commentP sc pos =<< render sc msg

consoleInternalCommentX' :: SharedContext -> PPS.Doc -> IO ()
consoleInternalCommentX' sc msg = consoleInternalCommentX sc =<< render sc msg


------------------------------------------------------------
-- unimplemented

-- | Complain about having reached an unimplemented code path.
--
--   This is partly like panic and partly like `errN`; the interface is
--   like panic, and it prints like panic, but it only throws `Fatal`
--   rather than a full panic.
unimplemented :: HasCallStack => SharedContext -> Text -> Text -> IO a
unimplemented sc loc msg = do
    let msglines = Supp.unimplementedMessage loc msg
    mapM_ (say sc MsgIsReady) msglines
    consoleInternalHardFail sc


