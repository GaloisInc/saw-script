{-# LANGUAGE ImplicitParams #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
module SAWServer.CryptolSetup
  ( cryptolLoadFile
  , cryptolLoadFileDescr
  , cryptolLoadModule
  , cryptolLoadModuleDescr
  ) where

import Control.Exception (SomeException, try)
import Control.Monad.IO.Class ( MonadIO(liftIO) )
import Control.Lens ( view, over )
import Data.Aeson (FromJSON(..), withObject, (.:))
import qualified Data.Text as T

import qualified Cryptol.Parser.AST as P
import Cryptol.Utils.Ident (textToModName)
import SAWCentral.Value (roSharedContext, rwGetCryptolEnv, rwSetCryptolEnv)
import qualified CryptolSAWCore.CryptolEnv as CEnv

import qualified Argo
import qualified Argo.Doc as Doc

-- XXX why are we importing what's theoretically the top-level interface from inside?
import SAWServer.SAWServer ( SAWState, sawTopLevelRO, sawTopLevelRW )
import SAWServer.Exceptions ( cryptolError )
import SAWServer.OK ( OK, ok )

cryptolLoadModuleDescr :: Doc.Block
cryptolLoadModuleDescr =
  Doc.Paragraph [Doc.Text "Load the specified Cryptol module."]

cryptolLoadModule :: CryptolLoadModuleParams -> Argo.Command SAWState OK
cryptolLoadModule (CryptolLoadModuleParams modName) =
  do sc <- roSharedContext . view sawTopLevelRO <$> Argo.getState
     rw <- view sawTopLevelRW <$> Argo.getState
     let cenv = rwGetCryptolEnv rw
     let qual = Nothing -- TODO add field to params
     let importSpec = Nothing -- TODO add field to params
     fileReader <- Argo.getFileReader
     cenv' <- liftIO $ try $ CEnv.withFileReader sc fileReader $
       CEnv.importCryptolModule sc cenv (Right modName) qual False CEnv.PublicAndPrivate importSpec
     case cenv' of
       Left (ex :: SomeException) -> Argo.raise $ cryptolError (show ex)
       Right cenv'' ->
         do Argo.modifyState $ over sawTopLevelRW $ rwSetCryptolEnv cenv''
            ok

newtype CryptolLoadModuleParams =
  CryptolLoadModuleParams P.ModName

instance FromJSON CryptolLoadModuleParams where
  parseJSON =
    withObject "params for \"SAW/Cryptol setup/load module\"" $ \o ->
    CryptolLoadModuleParams . textToModName <$> o .: "module name"

instance Doc.DescribedMethod CryptolLoadModuleParams OK where
  parameterFieldDescription =
    [ ("module name",
       Doc.Paragraph [Doc.Text "Name of module to load."])
    ]
  resultFieldDescription = []

cryptolLoadFileDescr :: Doc.Block
cryptolLoadFileDescr =
  Doc.Paragraph [Doc.Text "Load the given file as a Cryptol module."]


cryptolLoadFile :: CryptolLoadFileParams -> Argo.Command SAWState OK
cryptolLoadFile (CryptolLoadFileParams fileName) =
  do sc <- roSharedContext . view sawTopLevelRO <$> Argo.getState
     rw <- view sawTopLevelRW <$> Argo.getState
     let cenv = rwGetCryptolEnv rw
     let qual = Nothing -- TODO add field to params
     let importSpec = Nothing -- TODO add field to params
     fileReader <- Argo.getFileReader
     cenv' <- liftIO $ try $ CEnv.withFileReader sc fileReader $
       CEnv.importCryptolModule sc cenv (Left fileName) qual False CEnv.PublicAndPrivate importSpec
     case cenv' of
       Left (ex :: SomeException) -> Argo.raise $ cryptolError (show ex)
       Right cenv'' ->
         do Argo.modifyState $ over sawTopLevelRW $ rwSetCryptolEnv cenv''
            ok

newtype CryptolLoadFileParams =
  CryptolLoadFileParams FilePath

instance FromJSON CryptolLoadFileParams where
  parseJSON =
    withObject "params for \"SAW/Cryptol setup/load file\"" $ \o ->
    CryptolLoadFileParams . T.unpack <$> o .: "file"

instance Doc.DescribedMethod CryptolLoadFileParams OK where
  parameterFieldDescription =
    [ ("file",
       Doc.Paragraph [Doc.Text "File to load as a Cryptol module."])
    ]
  resultFieldDescription = []
