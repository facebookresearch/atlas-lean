/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.CentralizerConjugacy
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Tests for the centralizer criterion for an unsolvable conjugacy problem -/

open Cslib.Decidability Cslib.Decidability.GroupSubsetMembership
open MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
  (ConjugacyProblemSolvable)

-- The hypotheses hold for a proper subgroup: in the symmetric group on three letters, the
-- centralizer of a 3-cycle is the alternating group. In contrapositive form, a solution of the
-- conjugacy problem of the subgroup solves the membership problem.
example {n m : ℕ} {φ : FreeGroup (Fin n) →* Equiv.Perm (Fin 3)} (hφ : Function.Surjective φ)
    {ψ : FreeGroup (Fin m) →* alternatingGroup (Fin 3)} (hψ : Function.Surjective ψ)
    (h : ConjugacyProblemSolvable ψ.ker) :
    TM2Decidable (subsetMembership φ (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3)))) := by
  by_contra hP
  refine not_conjugacyProblemSolvable_of_centralizer_le (H := alternatingGroup (Fin 3)) le_rfl
    hφ hψ (a := finRotate 3) (Equiv.Perm.mem_alternatingGroup.2 (by decide))
    (fun g hg => ?_) hP h
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] at hg
  rw [Equiv.Perm.mem_alternatingGroup]
  revert g
  decide
