/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.MaxNashWelfareMaximinShare
import Mathlib.Tactic

/-!
# Tests for the maximin share guarantee of maximum Nash welfare

With one agent the bound is the whole maximin share; with two agents it is the golden ratio
conjugate `(√5 - 1) / 2`; and with main's existence of maximum Nash welfare allocations, some
allocation gives every agent the bound.
-/

namespace MathlibExt.GameTheory.FairDivision.Indivisible.MaxNashWelfareMaximinShareTests

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- With one agent, a maximum Nash welfare allocation gives her at least her maximin share. -/
example (v : Fin 1 → Fin 3 → ℝ) (hv : ∀ i g, 0 ≤ v i g) (A : Fin 3 → Fin 1)
    (hA : IsMaxNashWelfare v A) : maximinShare v 0 ≤ value v A 0 := by
  have h := mul_maximinShare_le_value_of_isMaxNashWelfare hv hA 0
  norm_num at h
  exact h

/-- With two agents, the bound is the golden ratio conjugate `(√5 - 1) / 2`. -/
example (v : Fin 2 → Fin 4 → ℝ) (hv : ∀ i g, 0 ≤ v i g) (A : Fin 4 → Fin 2)
    (hA : IsMaxNashWelfare v A) (i : Fin 2) :
    (√5 - 1) / 2 * maximinShare v i ≤ value v A i := by
  have h := mul_maximinShare_le_value_of_isMaxNashWelfare hv hA i
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hconst : 2 / (1 + √(4 * (Fintype.card (Fin 2) : ℝ) - 3)) = (√5 - 1) / 2 := by
    rw [Fintype.card_fin]
    norm_num
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith
  rwa [hconst] at h

/-- Some allocation gives every agent at least `2 / (1 + √(4n - 3))` of her maximin share. -/
example {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι] [DecidableEq γ] [Nonempty ι]
    (v : ι → γ → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ A : γ → ι, ∀ i,
      2 / (1 + √(4 * (Fintype.card ι : ℝ) - 3)) * maximinShare v i ≤ value v A i := by
  obtain ⟨A, hA⟩ := exists_isMaxNashWelfare v
  exact ⟨A, mul_maximinShare_le_value_of_isMaxNashWelfare hv hA⟩

end MathlibExt.GameTheory.FairDivision.Indivisible.MaxNashWelfareMaximinShareTests
