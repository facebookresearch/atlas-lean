/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GammaCore

open MathlibExt.GameTheory.ShapleyValue MathlibExt.GameTheory.ApproximateCore

-- With no agents, even factors above one are feasible.
example (c : CoopGame (Fin 0)) (γ : ℝ) : ∃ x, IsGammaCore c γ x := by
  apply ((gammaCore_iff_and_greatest_factor c).1 γ).2
  intro w hw
  have h : (Set.univ : Set (Fin 0)) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance
  have he : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
  simp [h, c.empty, he, hw.empty]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (c : CoopGame ι)

-- A negative grand cost reverses the usual monotonicity of the budget target.
example (hc : c.charFun Set.univ < 0) (h : ∃ x, IsGammaCore c 1 x) (γ : ℝ) (hγ : 1 ≤ γ) :
    ∃ x, IsGammaCore c γ x := by
  have criterion := (gammaCore_iff_and_greatest_factor c).1
  exact (criterion γ).2 fun w hw =>
    (mul_le_mul_of_nonpos_right hγ hc.le).trans ((criterion 1).1 h w hw)

-- With positive grand cost and a full-budget allocation the maximum factor is exactly one.
example (hc : 0 < c.charFun Set.univ) (h : ∃ x, IsGammaCore c 1 x) :
    IsGreatest {γ | ∃ x, IsGammaCore c γ x} 1 := by
  obtain ⟨v, _, hbest⟩ := (gammaCore_iff_and_greatest_factor c).2 hc
  obtain ⟨x, hx⟩ := hbest.1
  have hgrand := hx.noOvercharge Finset.univ
  rw [Finset.coe_univ] at hgrand
  have hle : v / c.charFun Set.univ ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hc).mp
    rw [one_mul]
    exact hx.budgetBalance.trans hgrand
  exact ⟨h, fun _ hγ => (hbest.2 hγ).trans hle⟩
