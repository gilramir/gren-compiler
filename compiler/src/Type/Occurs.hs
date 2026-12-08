{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

module Type.Occurs
  ( occurs,
    cyclic,
  )
where

import Data.Foldable (foldrM)
import Data.IORef (IORef, modifyIORef', readIORef)
import Data.IntMap.Strict qualified as IntMap
import Data.Map.Strict qualified as Map
import Type.Type as Type
import Type.UnionFind qualified as UF

-- OCCURS

occurs :: Type.Variable -> IO Bool
occurs var =
  occursHelp [] var False

occursHelp :: [Type.Variable] -> Type.Variable -> Bool -> IO Bool
occursHelp seen var foundCycle =
  if elem var seen
    then return True
    else do
      (Descriptor content _ _ _) <- UF.get var
      case content of
        FlexVar _ ->
          return foundCycle
        FlexSuper _ _ ->
          return foundCycle
        RigidVar _ ->
          return foundCycle
        RigidSuper _ _ ->
          return foundCycle
        Structure term ->
          let newSeen = var : seen
           in case term of
                App1 _ _ args ->
                  foldrM (occursHelp newSeen) foundCycle args
                Fun1 a b ->
                  occursHelp newSeen a
                    =<< occursHelp newSeen b foundCycle
                EmptyRecord1 _ ->
                  return foundCycle
                Record1 fields ext ->
                  occursHelp newSeen ext
                    =<< foldrM (occursHelp newSeen) foundCycle (Map.elems fields)
        Alias _ _ args _ ->
          foldrM (occursHelp (var : seen)) foundCycle (map snd args)
        Error ->
          return foundCycle

-- CYCLES ANYWHERE

-- | Whether a cycle can be reached from this variable, sharing what earlier
-- calls found: the classes a walk is inside are 1 in the table, and those it
-- has finished, with no cycle under them, are 2. A class met again while it is
-- 1 closes a cycle. Each class is walked once over all calls.
--
-- 'occurs' is asked only about a let's names, right after the let is solved,
-- and a cycle can close later: a lambda's argument types are checked when its
-- own let ends, and its type meets the parameter it is passed to afterwards.
-- Such a cycle sat in an expression's type with no error, and the walk that
-- turns each node's type into Core then never ended, the compiler's memory
-- growing until it was killed with nothing printed (compiler#97,
-- elm/compiler#2241; geng-lang gren-open-issues.md §GI3). 'Type.Solve.run'
-- asks this about every node's type after a solve with no errors.
cyclic :: IORef (IntMap.IntMap Int) -> Type.Variable -> IO Bool
cyclic table var =
  do
    key <- UF.pointId var
    known <- readIORef table
    case IntMap.lookup key known of
      Just 1 ->
        return True
      Just _ ->
        return False
      Nothing ->
        do
          modifyIORef' table (IntMap.insert key 1)
          (Descriptor content _ _ _) <- UF.get var
          found <- anyCyclic table (children content)
          modifyIORef' table (IntMap.insert key 2)
          return found

anyCyclic :: IORef (IntMap.IntMap Int) -> [Type.Variable] -> IO Bool
anyCyclic _ [] = return False
anyCyclic table (var : vars) =
  do
    found <- cyclic table var
    if found then return True else anyCyclic table vars

children :: Content -> [Type.Variable]
children content =
  case content of
    Structure term ->
      case term of
        App1 _ _ args -> args
        Fun1 a b -> [a, b]
        EmptyRecord1 _ -> []
        Record1 fields ext -> ext : Map.elems fields
    Alias _ _ args real -> real : map snd args
    _ -> []
