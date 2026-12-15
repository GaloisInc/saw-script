{-# LANGUAGE OverloadedStrings #-}
-- | Support for the MIR @verify@ and @assume@ commands.
module SAWServer.MIRVerify
  ( mirVerify
  , mirVerifyDescr
  , mirAssume
  , mirAssumeDescr
  ) where

import Prelude hiding (mod)
import Control.Lens
import Data.Bitraversable (Bitraversable(bitraverse))
import qualified Data.Map as Map

import CryptolServer.Data.Expression (Expression)

import qualified SAWCentral.Position as Pos
import SAWCentral.Crucible.MIR.Builtins
    ( mir_unsafe_assume_spec, mir_verify )
import SAWCentral.Value (rwGetCryptolEnv, roSharedContext)

import qualified Argo
import qualified Argo.Doc as Doc
import SAWServer.SAWServer
    ( SAWState,
      SAWTask(MIRSetup),
      sawEnv,
      sawTask,
      sawTopLevelRO,
      sawTopLevelRW,
      pushTask,
      dropTask,
      setServerVal,
      getGhosts,
      getMIRModule,
      getMIRMethodSpecIR )
import SAWServer.CryptolExpression (getCryptolExpr)
import SAWServer.Data.Contract ( ContractMode(..) )
import SAWServer.Data.MIRType ( JSONMIRType )
import SAWServer.Exceptions ( notAtTopLevel )
import SAWServer.MIRSetup ( compileMIRContract )
import SAWServer.OK ( OK, ok )
import SAWServer.ProofScript
    ( ProofScript(ProofScript), interpretProofScript )
import SAWServer.TopLevel ( tl )
import SAWServer.VerifyCommon
    ( AssumeParams(AssumeParams), VerifyParams(VerifyParams) )

mirVerifyAssume :: ContractMode -> VerifyParams (JSONMIRType Expression) -> Argo.Command SAWState OK
mirVerifyAssume mode (VerifyParams modName fun lemmaNames checkSat contract script lemmaName) =
  do tasks <- view sawTask <$> Argo.getState
     case tasks of
       (_:_) -> Argo.raise $ notAtTopLevel $ map fst tasks
       [] ->
         do pushTask (MIRSetup lemmaName)
            state <- Argo.getState
            rm <- getMIRModule modName
            let sc = roSharedContext (view sawTopLevelRO state)
                cenv = rwGetCryptolEnv (view sawTopLevelRW state)
                sawenv = view sawEnv state
            fileReader <- Argo.getFileReader
            ghostEnv <- Map.fromList <$> getGhosts
            -- XXX: we ought to be able to do better than this
            let srcPos = Pos.PosInternal "SAWServer"
            setup <- compileMIRContract fileReader sc ghostEnv cenv sawenv <$>
                     bitraverse (traverse getCryptolExpr) getCryptolExpr contract
            let setup' = Pos.WithPos srcPos setup
            res <- case mode of
              VerifyContract -> do
                lemmas <- mapM getMIRMethodSpecIR lemmaNames
                proofScript <- interpretProofScript script
                tl $ mir_verify rm fun lemmas checkSat setup' proofScript
              AssumeContract ->
                tl $ mir_unsafe_assume_spec rm fun setup'
            dropTask
            setServerVal lemmaName res
            ok

mirVerify :: VerifyParams (JSONMIRType Expression) -> Argo.Command SAWState OK
mirVerify = mirVerifyAssume VerifyContract

mirVerifyDescr :: Doc.Block
mirVerifyDescr =
  Doc.Paragraph [Doc.Text "Verify the named MIR method meets its specification."]

mirAssume :: AssumeParams (JSONMIRType Expression) -> Argo.Command SAWState OK
mirAssume (AssumeParams modName fun contract lemmaName) =
  mirVerifyAssume AssumeContract (VerifyParams modName fun [] False contract (ProofScript []) lemmaName)

mirAssumeDescr :: Doc.Block
mirAssumeDescr =
  Doc.Paragraph [Doc.Text "Assume the named MIR method meets its specification."]
