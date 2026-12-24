/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BonferroniOverlapRemainder
import Mathlib.Tactic.NormNum

/-! # Tests of inclusion–exclusion at low and high multiplicities -/

namespace MathlibExtTest.BonferroniOverlapRemainder

open Finset FiniteEventFamily

-- Three identical events of mass one: the pair bound is zero, not one, and the remainder is one.
example : partialUnion (fun _ : Unit => (1 : ℝ)) (fun _ => (univ : Finset (Fin 3))) 2 = 0 := by
  have h := union_sub_partial_eq (fun _ : Unit => (1 : ℝ)) (fun _ => (univ : Finset (Fin 3))) 2
  norm_num at h
  linarith

-- Above the support multiplicity the truncation is already exact, whatever the indexing size.
example {I : Type*} [Fintype I] [DecidableEq I] (H : Bool → Finset I) (hH : (H true).card ≤ 2) :
    (∑ x : Bool, if (H x).card = 0 then 0 else (if x then 1 else 0 : ℝ)) =
      partialUnion (fun x : Bool => if x then (1 : ℝ) else 0) H 2 := by
  apply (bonferroni_with_equality _ (fun x => by cases x <;> norm_num) H 2).2.2.mpr
  intro x hx
  cases x <;> simp_all

-- This is a genuine equality case even if the zero-mass point meets three events.
example : (∑ x : Bool, if (if x then ({0, 1} : Finset (Fin 3)) else univ).card = 0
      then 0 else (if x then 1 else 0 : ℝ)) =
    partialUnion (fun x : Bool => if x then (1 : ℝ) else 0)
      (fun x : Bool => if x then ({0, 1} : Finset (Fin 3)) else univ) 2 := by
  apply (bonferroni_with_equality _ (fun x => by cases x <;> norm_num) _ 2).2.2.mpr
  intro x; cases x <;> norm_num

example (w : Bool → ℝ) (H : Bool → Finset (Fin 0)) : partialUnion w H 0 = 0 := by
  simp [partialUnion]

end MathlibExtTest.BonferroniOverlapRemainder
