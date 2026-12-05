{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternGuards #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}

{- |
Module      : SAWScript.REPL.Data
Description :
License     : BSD3
Maintainer  : saw@galois.com
Stability   : provisional

Data extraction supporting REPL commands.
-}

module SAWScript.REPL.Data (
    getCryptolExprNames,
    getCryptolTypeNames,
    getSAWScriptValueNames,
    getSAWScriptTypeNames,
    getSAWScriptVarEnv,
    getSAWScriptTypeEnv,
 ) where

import Data.Maybe (mapMaybe)
import qualified Data.Set as Set
import qualified Data.Map as Map
--import Data.Map (Map)
--import qualified Data.Text as Text
import Data.Text (Text)

import qualified Cryptol.ModuleSystem.NamingEnv as MN
import Cryptol.Utils.Ident (Namespace(..))

import qualified SAWSupport.ScopedMap as ScopedMap
import qualified CryptolSAWCore.Pretty as CryPP
import CryptolSAWCore.CryptolEnv

import qualified SAWCentral.AST as AST
import SAWCentral.Value (TopLevelRW(..))

import qualified SAWScript.Typechecker as Ty
import SAWScript.REPL.Monad
import Control.Monad.IO.Class (liftIO)


-- | Get visible Cryptol variable names.
getCryptolExprNames :: REPL [Text]
getCryptolExprNames =
  do sc <- rwSharedContext <$> getTopLevelRW
     cenv <- getCryptolEnv
     fNames <- liftIO $ getNamingEnv sc cenv
     let keys = Map.keys (MN.namespaceMap NSValue fNames)
     return (map CryPP.pp keys)

-- | Get visible Cryptol type names.
getCryptolTypeNames :: REPL [Text]
getCryptolTypeNames = 
  do sc <- rwSharedContext <$> getTopLevelRW
     cenv <- getCryptolEnv
     fNames <- liftIO $ getNamingEnv sc cenv
     let keys = Map.keys (MN.namespaceMap NSType fNames)
     return (map CryPP.pp keys)

-- | Get visible variable names for Haskeline completion.
getSAWScriptValueNames :: REPL [Text]
getSAWScriptValueNames = do
  rw <- getTopLevelRW
  tcenv <- getTCIncremental
  let (valenv, _tyenv) = Ty.browse tcenv
  let avail = rwPrimsAvail rw
      visible (_, lc, _, _) = Set.member lc avail
  pure $ ScopedMap.allKeys $ ScopedMap.filter visible valenv

-- | Get visible type names for Haskeline completion.
getSAWScriptTypeNames :: REPL [Text]
getSAWScriptTypeNames = do
  rw <- getTopLevelRW
  tcenv <- getTCIncremental
  let (_varenv, tyenv) = Ty.browse tcenv
  let avail = rwPrimsAvail rw
      visible (lc, _) = Set.member lc avail
  pure $ ScopedMap.allKeys $ ScopedMap.filter visible tyenv

-- Type shorthand for list of pairs of names and types.
type VarEnvList = [(Text, AST.Schema)]

-- | Get names and printed types from the SAWScript typechecker's
--   variable environment.
--
--   Returns the rebindable environment and a list of scopes, with the
--   innermost scope last. (That's the normal print order.)
--
getSAWScriptVarEnv :: REPL (VarEnvList, [VarEnvList])
getSAWScriptVarEnv = do
  rw <- getTopLevelRW
  tcenv <- getTCIncremental
  let (varenv, _tyenv) = Ty.browse tcenv
  let avail = rwPrimsAvail rw

  -- Get the rebindable globals separately. (These are always visible.)
  let extractRB (x, (_pos, _lc, rb, ty)) = case rb of
        AST.ReadOnlyVar -> Nothing
        AST.RebindableVar -> Just (x, ty)
      rebindables = mapMaybe extractRB $ ScopedMap.allAssocs varenv

  -- Get the scopes.
  --
  -- Reverse the list so the innermost is last, because that's what
  -- people will expect to see when it's printed.
  --
  let extractVar (x, (_pos, lc, rb, ty)) = case rb of
        AST.ReadOnlyVar | Set.member lc avail -> Just (x, ty)
        AST.ReadOnlyVar | otherwise -> Nothing
        AST.RebindableVar -> Nothing
      extractScope entries = mapMaybe extractVar entries
      scopes = map extractScope $ reverse $ ScopedMap.scopedAssocs varenv

  return (rebindables, scopes)

-- | Type shorthand for list of pairs of names and type expansions.
type TypeEnvList = [(Text, AST.NamedType)]

-- | Get names and printed types from the SAWScript type environment.
--
--   Returns a list of scopes, with the innermost scope last. (That's
--   the normal print order.)
--
getSAWScriptTypeEnv :: REPL [TypeEnvList]
getSAWScriptTypeEnv = do
  rw <- getTopLevelRW
  tcenv <- getTCIncremental
  let (_varenv, tyenv) = Ty.browse tcenv
  let avail = rwPrimsAvail rw

  -- Get the scopes.
  --
  -- Reverse the list so the innermost is last, because that's what
  -- people will expect to see when it's printed.
  --
  let extractTyVar (x, (lc, ty)) =
        if Set.member lc avail then Just (x, ty)
        else Nothing
      extractScope entries = mapMaybe extractTyVar entries
      scopes = map extractScope $ reverse $ ScopedMap.scopedAssocs tyenv

  return scopes
