{-# LANGUAGE OverloadedStrings #-}

module SAWServer.LLVMVerify
  ( llvmVerify
  , llvmVerifyDescr
  , llvmVerifyX86
  , llvmVerifyX86Descr
  , llvmAssume
  , llvmAssumeDescr
  ) where

import Prelude hiding (mod)
import Control.Lens ( view )
import qualified Data.Map as Map
import Data.Text (Text)

import qualified SAWCentral.Position as Pos
import SAWCentral.Crucible.LLVM.Builtins
    ( llvm_unsafe_assume_spec, llvm_verify )
import SAWCentral.Crucible.LLVM.X86 ( llvm_verify_x86 )
import SAWCentral.Value (rwGetCryptolEnv, roSharedContext)

import qualified Argo
import qualified Argo.Doc as Doc
import SAWServer.SAWServer
    ( SAWState,
      SAWTask(LLVMSetup),
      sawTask,
      sawTopLevelRO,
      sawTopLevelRW,
      pushTask,
      dropTask,
      setServerVal,
      getGhosts,
      getLLVMModule,
      getLLVMMethodSpecIR )
import SAWServer.CryptolExpression (getCryptolExpr)
import SAWServer.Data.Contract ( ContractMode(..) )
import SAWServer.Data.LLVMType ( JSONLLVMType )
import SAWServer.Exceptions ( notAtTopLevel )
import SAWServer.LLVMSetup ( compileLLVMContract )
import SAWServer.OK ( OK, ok )
import SAWServer.ProofScript
    ( ProofScript(ProofScript), interpretProofScript )
import SAWServer.TopLevel ( tl )
import SAWServer.VerifyCommon
    ( AssumeParams(AssumeParams),
      X86VerifyParams(X86VerifyParams),
      X86Alloc(X86Alloc),
      VerifyParams(VerifyParams) )

llvmVerifyAssume :: Text -> ContractMode -> VerifyParams JSONLLVMType -> Argo.Command SAWState OK
llvmVerifyAssume execFunc mode (VerifyParams modName fun lemmaNames checkSat contract script lemmaName) =
  do tasks <- view sawTask <$> Argo.getState
     case tasks of
       (_:_) -> Argo.raise $ notAtTopLevel $ map fst tasks
       [] ->
         do pushTask (LLVMSetup lemmaName)
            state <- Argo.getState
            mod <- getLLVMModule modName
            let sc = roSharedContext (view sawTopLevelRO state)
                cenv = rwGetCryptolEnv (view sawTopLevelRW state)
            fileReader <- Argo.getFileReader
            ghostEnv <- Map.fromList <$> getGhosts
            -- XXX: we ought to be able to do better than this
            let srcPos = Pos.PosInternal "SAWServer"
            setup <- compileLLVMContract execFunc fileReader sc ghostEnv cenv <$>
                     traverse getCryptolExpr contract
            let setup' = Pos.WithPos srcPos setup
            res <- case mode of
              VerifyContract -> do
                lemmas <- mapM getLLVMMethodSpecIR lemmaNames
                proofScript <- interpretProofScript script
                tl $ llvm_verify mod fun lemmas checkSat setup' proofScript
              AssumeContract ->
                tl $ llvm_unsafe_assume_spec mod fun setup'
            dropTask
            setServerVal lemmaName res
            ok



llvmVerifyDescr :: Doc.Block
llvmVerifyDescr =
  Doc.Paragraph [Doc.Text "Verify the named LLVM function meets its specification."]

-- We have tentatively decided for now that this (and other functions)
-- will use "SAW/LLVM/verify" (the name of the remote API function) as
-- the current function name for position tracking purposes. If this
-- ends up being ugly in the Python error reporting, we could do
-- something else, like have the protocol pass the other side's name
-- through and fall back to the entry point if that's not given.
--
-- It is too early to assess this. Right now the state of the art in
-- most places is to just use "SAWServer" as the beginning and end of
-- all source positions, and this is a first step forward from that.
-- FUTURE...
--
llvmVerify :: VerifyParams JSONLLVMType -> Argo.Command SAWState OK
llvmVerify = llvmVerifyAssume "SAW/LLVM/verify" VerifyContract





llvmAssumeDescr :: Doc.Block
llvmAssumeDescr =
  Doc.Paragraph [Doc.Text $ "Assume the function meets its specification."]

llvmAssume :: AssumeParams JSONLLVMType -> Argo.Command SAWState OK
llvmAssume (AssumeParams modName fun contract lemmaName) =
  llvmVerifyAssume "SAW/LLVM/assume" AssumeContract (VerifyParams modName fun [] False contract (ProofScript []) lemmaName)





llvmVerifyX86Descr :: Doc.Block
llvmVerifyX86Descr =
  Doc.Paragraph [ Doc.Text "Verify an x86 function from an ELF file for use as"
                , Doc.Text " an override in an LLVM verification meets its specification."]

llvmVerifyX86 :: X86VerifyParams JSONLLVMType -> Argo.Command SAWState OK
llvmVerifyX86 (X86VerifyParams modName objName fun globals _lemmaNames checkSat contract script lemmaName) =
  do tasks <- view sawTask <$> Argo.getState
     case tasks of
       (_:_) -> Argo.raise $ notAtTopLevel $ map fst tasks
       [] ->
         do let execFunc = "SAW/LLVM/verify x86"
            pushTask (LLVMSetup lemmaName)
            state <- Argo.getState
            mod <- getLLVMModule modName
            let sc = roSharedContext (view sawTopLevelRO state)
                cenv = rwGetCryptolEnv (view sawTopLevelRW state)
                allocs = map (\(X86Alloc name size) -> (name, size)) globals
            proofScript <- interpretProofScript script
            fileReader <- Argo.getFileReader
            ghostEnv <- Map.fromList <$> getGhosts
            -- XXX: we ought to be able to do better than this
            let srcPos = Pos.PosInternal "SAWServer"
            setup <- compileLLVMContract execFunc fileReader sc ghostEnv cenv <$>
                     traverse getCryptolExpr contract
            let setup' = Pos.WithPos srcPos setup
            res <- tl $ llvm_verify_x86 mod objName fun allocs checkSat setup' proofScript
            dropTask
            setServerVal lemmaName res
            ok
