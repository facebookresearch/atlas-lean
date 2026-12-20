/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Complexity.ProductTestHardwiring
import Mathlib.Tactic

/-! # Restricted tests can be blind to perfectly distinguishable laws -/

namespace MathlibExt.Complexity.ProductTestHardwiringTest
open ProductTestHardwiring Finset

private noncomputable def p (x : Bool × Bool) : ℝ := if x.2 then 0 else 1/2
private noncomputable def q (x : Bool × Bool) : ℝ := if x.2 then 1/2 else 0
private noncomputable def C := {f : (Bool × Bool) → Bool | ∃ g : Bool → Bool, f = g ∘ Prod.fst}

-- The hidden bit distinguishes the two one-sample laws perfectly (their TV distance is one).
example : accept q Prod.snd - accept p Prod.snd = 1 := by
  norm_num [accept, p, q, Fintype.sum_prod_type, Fintype.sum_bool]

-- Any Boolean operation on all k visible bits still has zero gap: every hardwiring
-- depends on the visible bit alone. This does not assume TV closeness on full tuples.
example (k : ℕ) (f : (Fin k → Bool) → Bool) :
    let T (v : Fin k → Bool × Bool) := f (fun i ↦ (v i).1)
    productAccept (fun _ ↦ p) T = productAccept (fun _ ↦ q) T := by
  intro T
  have hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := by
    constructor <;> simp [p, Fintype.sum_prod_type]
  have hq : (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1 := by
    constructor <;> simp [q, Fintype.sum_prod_type]
  have hc (u) (hu : u ∈ C) : |accept p u - accept q u| ≤ 0 := by
    obtain ⟨g,rfl⟩ := hu; simp [accept, p, q, Fintype.sum_prod_type]
  have hw (i : Fin k) (w : {j : Fin k // j ≠ i} → Bool × Bool) : wire T i w ∈ C := by
    refine ⟨fun b ↦ wire T i w (b,false), ?_⟩
    funext x; apply congrArg f; funext j
    by_cases h : j = i <;> simp [Equiv.piSplitAt_symm_apply, h]
  have h := copies p q hp hq C hc k T hw
  simpa [sub_eq_zero] using h

private noncomputable def fair (_ : Bool) : ℝ := 1/2
private noncomputable def zeroBit (v : Bool) : ℝ := if v then 0 else 1
private noncomputable def both (v : Fin 2 → Bool) := v 0 && v 1
-- For AND of two bits, switching from two fair bits to two deterministic zeros gives gap 1/4.
-- Fixing the first bit to true exposes single-bit gap 1/2. The positive advice mass is 1/2.
example : productAccept (fun _ ↦ fair) both - productAccept (fun _ ↦ zeroBit) both = 1/4 := by
  unfold productAccept accept
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, ← (finTwoArrowEquiv Bool).symm.sum_comp
    (fun v ↦ (∏ i, zeroBit (v i)) * if both v then (1 : ℝ) else 0)]
  norm_num [fair, zeroBit, both, Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_two,
    finTwoArrowEquiv_symm_apply]

example : let w (_ : {j : Fin 2 // j ≠ 1}) := true
    advice (fun _ ↦ fair) (fun _ ↦ zeroBit) 1 w = 1/2 ∧
    accept fair (wire both 1 w) - accept zeroBit (wire both 1 w) = 1/2 := by
  dsimp only; have hu : (univ : Finset {j : Fin 2 // j ≠ 1}) = {⟨0,by decide⟩} := by decide
  norm_num [advice, wire, both, accept, hu, fair, zeroBit, Fintype.sum_bool,
    Equiv.piSplitAt_symm_apply]

end MathlibExt.Complexity.ProductTestHardwiringTest
