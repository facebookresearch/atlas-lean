/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.ExtContinuity

/-!
# Vanishing from a resolution with two columns

Let `K` be an exact chain complex in an abelian category, read as a resolution
`⋯ → K₂ → K₁ → K₀ → 0` of `K₀`. If for every `b` the complexes `Ext^b(K₁, F) → Ext^b(K₂, F) → ⋯`
are exact from the third term on, and `Ext^c(K₁, F)` and `Ext^c(K₂, F)` vanish for `c > e`, then
`Ext^m(K₀, F)` vanishes for `m > e + 1`.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Abelian

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {K : ChainComplex C ℕ}
  (hK : ∀ n, K.ExactAt n) {F : C}

-- Exactness of `Ext^b(K_•, F)` at the term `K_{m+1}`.
def ExtExactAt (K : ChainComplex C ℕ) (F : C) (b m : ℕ) : Prop :=
  ∀ y : Ext (K.X (m + 1)) F b, pull (K.d (m + 2) (m + 1)) y = 0 →
    ∃ η : Ext (K.X m) F b, pull (K.d (m + 1) m) η = y

include hK in
-- Classes on the cycles extend to the terms, from the second term on.
theorem exists_pull_iCycles_eq (hex : ∀ b, ∀ m ≥ 2, ExtExactAt K F b m) :
    ∀ (b m : ℕ), 2 ≤ m → ∀ ξ : Ext (K.cycles m) F b, ∃ η : Ext (K.X m) F b,
      pull (K.iCycles m) η = ξ := by
  intro b
  induction b with
  | zero =>
    intro m hm ξ
    obtain ⟨η, hη⟩ := hex 0 m hm (pull (K.toCycles (m + 1) m) ξ) (by
      rw [← pull_comp, HomologicalComplex.d_toCycles, pull_zero_map])
    refine ⟨η, ?_⟩
    have := epi_toCycles_of_exactAt K m (hK m)
    have h1 : pull (K.toCycles (m + 1) m) (pull (K.iCycles m) η - ξ) = 0 := by
      rw [map_sub, ← pull_comp, HomologicalComplex.toCycles_i, hη, sub_self]
    exact sub_eq_zero.1 (pull_injective_of_epi _ _ h1)
  | succ c ih =>
    intro m hm ξ
    obtain ⟨η, hη⟩ := hex (c + 1) m hm (pull (K.toCycles (m + 1) m) ξ) (by
      rw [← pull_comp, HomologicalComplex.d_toCycles, pull_zero_map])
    let S := (cyclesShortComplex C m).obj K
    have hS : S.ShortExact := shortExact_cyclesShortComplex K m (hK m)
    have h1 : pull S.g (ξ - pull (K.iCycles m) η) = 0 := by
      change pull (K.toCycles (m + 1) m) _ = 0
      rw [map_sub, ← pull_comp, HomologicalComplex.toCycles_i, hη, sub_self]
    obtain ⟨ζ, hζ⟩ := exists_connect hS _ h1
    obtain ⟨θ, hθ⟩ := ih (m + 1) (by omega) ζ
    refine ⟨η, ?_⟩
    have h2 : connect hS ζ = 0 := by
      rw [← hθ]
      exact connect_pull hS θ
    rw [h2] at hζ
    exact (sub_eq_zero.1 hζ.symm).symm

include hK in
-- **Vanishing from two columns.**
theorem ext_eq_zero_of_two_columns (hex : ∀ b, ∀ m ≥ 2, ExtExactAt K F b m) {e : ℕ}
    (h₁ : ∀ c > e, ∀ y : Ext (K.X 1) F c, y = 0) (h₂ : ∀ c > e, ∀ y : Ext (K.X 2) F c, y = 0)
    {m : ℕ} (hm : e + 1 < m) (x : Ext (K.X 0) F m) : x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have hi : IsIso (K.iCycles 0) := by
    have : K.d 0 0 = 0 := K.shape _ _ (by simp)
    exact K.isIso_iCycles 0 0 (by simp) this
  refine pull_injective_of_isIso (K.iCycles 0) x ?_
  let S₀ := (cyclesShortComplex C 0).obj K
  have hS₀ : S₀.ShortExact := shortExact_cyclesShortComplex K 0 (hK 0)
  let S₁ := (cyclesShortComplex C 1).obj K
  have hS₁ : S₁.ShortExact := shortExact_cyclesShortComplex K 1 (hK 1)
  obtain ⟨ζ₁, hζ₁⟩ := exists_connect hS₀ (pull (K.iCycles 0) x) (h₁ _ (by omega) _)
  obtain ⟨ζ₂, hζ₂⟩ := exists_connect hS₁ ζ₁ (h₂ _ (by omega) _)
  obtain ⟨θ, hθ⟩ := exists_pull_iCycles_eq hK hex j 2 le_rfl ζ₂
  have h3 : connect hS₁ ζ₂ = 0 := by
    rw [← hθ]
    exact connect_pull hS₁ θ
  rw [h3] at hζ₂
  rw [← hζ₁, ← hζ₂]
  exact connect_zero hS₀

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
