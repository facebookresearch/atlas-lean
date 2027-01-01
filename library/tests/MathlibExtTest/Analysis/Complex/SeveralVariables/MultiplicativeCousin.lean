/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.MultiplicativeCousin
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Tests for `MathlibExt.SeveralComplexVariables.MultiplicativeCousinSolvable`.

* Cousin data force $h_{ii} = 1$ on $U_i$.
* On every open cover, the constant $1$ is Cousin data, split by the constant $1$.
* On the cover of $\mathbb{C}^n$ by two copies of itself, the constant $2$ is not Cousin data,
  since $2 \cdot 2 \ne 1$.
* If the cover contains $U$ itself as $U_{i_0}$, every Cousin data split, with $a_j = h_{j i_0}$.
* The empty set has solvable multiplicative Cousin problem.
* The set $\{0\}$ in $\mathbb{C}^1$ is not open, so its multiplicative Cousin problem is not
  solvable. -/

open Set MathlibExt.SeveralComplexVariables

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.MultiplicativeCousin

variable {n : ℕ} {ι : Type}

-- Cousin data force `h i i = 1` on `V i`.
example (U : Set (Fin n → ℂ)) (V : ι → Set (Fin n → ℂ)) (h : ι → ι → (Fin n → ℂ) → ℂ)
    (hd : IsMultiplicativeCousinData U V h) (i : ι) (z : Fin n → ℂ) (hz : z ∈ V i) :
    h i i z = 1 := by
  have h2 := hd.2.2.2.1 i i z ⟨hz, hz⟩
  have h3 := hd.2.2.2.2 i i i z ⟨⟨hz, hz⟩, hz⟩
  linear_combination h3 - h i i z * h2

-- On every open cover the constant `1` is Cousin data, split by the constant `1`.
example (V : ι → Set (Fin n → ℂ)) (hV : ∀ i, IsOpen (V i)) :
    IsMultiplicativeCousinData (⋃ i, V i) V (fun _ _ _ => 1) ∧
      IsHolomorphicSplitting V (fun _ _ _ => 1) (fun _ _ => 1) := by
  refine ⟨⟨hV, rfl, fun _ _ => differentiableOn_const 1, fun _ _ _ _ => mul_one 1,
    fun _ _ _ _ _ => by norm_num⟩,
    fun _ => differentiableOn_const 1, fun _ _ _ => one_ne_zero, fun _ _ _ _ => by norm_num⟩

-- The constant `2` on the cover of `ℂⁿ` by two copies of itself is not Cousin data.
example : ¬ IsMultiplicativeCousinData (n := n) univ (fun _ : Bool => univ) (fun _ _ _ => 2) := by
  intro hd
  have := hd.2.2.2.1 true false 0 ⟨mem_univ _, mem_univ _⟩
  norm_num at this

-- A cover containing `U` itself: every Cousin data split, with `a j = h j i₀`.
example (U : Set (Fin n → ℂ)) (V : ι → Set (Fin n → ℂ)) (h : ι → ι → (Fin n → ℂ) → ℂ)
    (hd : IsMultiplicativeCousinData U V h) (i₀ : ι) (hi₀ : V i₀ = U) :
    IsHolomorphicSplitting V h (fun j => h j i₀) := by
  obtain ⟨-, hcov, hdiff, h2, h3⟩ := hd
  have hne : ∀ i j, ∀ z ∈ V i ∩ V j, h i j z ≠ 0 := fun i j z hz h0 => by
    simpa [h0] using h2 i j z hz
  have hsub : ∀ j, V j ⊆ V i₀ := fun j => hi₀ ▸ hcov ▸ subset_iUnion V j
  refine ⟨fun j => (hdiff j i₀).mono fun z hz => ⟨hz, hsub j hz⟩,
    fun j z hz => hne j i₀ z ⟨hz, hsub j hz⟩, fun j k z hz => ?_⟩
  have hk0 : h k i₀ z ≠ 0 := hne k i₀ z ⟨hz.2, hsub k hz.2⟩
  have hj0 : h i₀ j z ≠ 0 := hne i₀ j z ⟨hsub j hz.1, hz.1⟩
  have hc := h3 j k i₀ z ⟨hz, hsub j hz.1⟩
  have hd2 := h2 i₀ j z ⟨hsub j hz.1, hz.1⟩
  rw [eq_div_iff hk0]
  change h j k z * h k i₀ z = h j i₀ z
  have hji : h j i₀ z = 1 / h i₀ j z := by field_simp; linear_combination hd2
  rw [hji]
  field_simp
  linear_combination hc

-- The empty set has solvable multiplicative Cousin problem.
example : MultiplicativeCousinSolvable (n := n) ∅ := by
  refine ⟨isOpen_empty, fun ι V h hd => ⟨fun _ _ => 1, fun i => ?_, fun i z hz => ?_,
    fun i j z hz => ?_⟩⟩
  all_goals have hVi : V i = ∅ := eq_empty_of_subset_empty (hd.2.1 ▸ subset_iUnion V i)
  · rw [hVi]
    exact differentiableOn_empty
  · rw [hVi] at hz
    exact absurd hz (notMem_empty z)
  · rw [hVi] at hz
    exact absurd hz.1 (notMem_empty z)

-- A set that is not open is not solvable.
example : ¬ MultiplicativeCousinSolvable (n := 1) {0} := by
  rintro ⟨hopen, -⟩
  exact not_isOpen_singleton (0 : Fin 1 → ℂ) hopen

end MathlibExtTest.Analysis.Complex.SeveralVariables.MultiplicativeCousin
