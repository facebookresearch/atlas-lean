/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy

open Cslib.FiniteStateConjugacy
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)
open MathlibExt.GroupTheory.FiniteStateConjugacyProblemKourovka16Problem34Wanted

-- A fixed finite family witnesses the failure; no uniformity in the choice of family is needed.
example : ∃ (d k : ℕ) (g : Fin k → Equiv.Perm (List (Fin d))),
    (∀ i, IsFiniteStateAut (g i)) ∧ ¬ComputablePred fun p : Word k × Word k =>
      IsConj (wordValue g p.1) (wordValue g p.2) := by
  by_contra! h
  exact finiteStateConjugacyDecidable_refuted h

-- The empty word tests membership of the unlit origin vector.
example (B : Finset (Vec Bool)) :
    IsConj (wordValue (gens B) (shearWord B))
      (wordValue (gens B) (baseWord B ++ shearWord B)) ↔ cursor 0 ∈ generated B := by
  exact spell_conjugate B []
