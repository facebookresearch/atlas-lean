/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.PathwiseLSTDFiniteSample

/-!
# Tests for pathwise least-squares temporal differences

* With the whole space as the subspace, the projected fixed point bound is the a posteriori
  bound `‖v - w‖ ≤ ‖T v - v‖ / (1 - γ)` for the fixed point `w` of a `γ`-contraction, as in
  Mathlib's `ContractingWith.dist_fixedPoint_le`.
* Two times, rewards `1`, `γ = 1/2` and the constant feature `(1, 1)`: the vector `(4/3, 4/3)`
  solves the pathwise LSTD equations.
* The Markov property `P(X_{t+1} = y | ℱ_t) = P(X_t, y)` gives the hypothesis
  `E[V(X_{t+1}) | ℱ_t] = ∑_y P(X_t, y) V(y)` of the finite-sample bound.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PathwiseLSTDFiniteSample

open Cslib.Algorithms.Lean.MarkovDecision MeasureTheory Filter

-- The whole space: the a posteriori bound for the fixed point of a contraction.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E → E} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hT : ∀ y z, ‖T y - T z‖ ≤ γ * ‖y - z‖)
    {w : E} (hw : T w = w) (v : E) : ‖v - w‖ ≤ ‖T v - v‖ / (1 - γ) := by
  have h := (existsUnique_and_norm_sub_le_of_projected_fixed_point ⊤ hγ0 hγ1 hT).2 w trivial
    (fun f _ => by simp [hw]) v
  simpa [Submodule.starProjection_top] using h

/-- The constant feature `(1, 1)` on two times. -/
noncomputable def one₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

-- Two times, rewards `1`, `γ = 1/2`: `(4/3, 4/3)` solves the pathwise LSTD equations.
example : (4 / 3 : ℝ) • one₂ ∈ Submodule.span ℝ {one₂} ∧
    ∀ f ∈ Submodule.span ℝ {one₂},
      inner ℝ (pathwiseBellman (1 / 2) (fun _ => 1) ((4 / 3 : ℝ) • one₂) - (4 / 3 : ℝ) • one₂)
        f = 0 := by
  refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), fun f hf => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  rw [inner_smul_right]
  simp [pathwiseBellman, one₂, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num

-- The Markov property gives the conditional mean of the next value.
example {Ω 𝒳 : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    {P : 𝒳 → 𝒳 → ℝ} {V : 𝒳 → ℝ} {X : ℕ → Ω → 𝒳} (hX : ∀ t, Measurable[ℱ t] (X t))
    (hmarkov : ∀ t y, μ[{ω | X (t + 1) ω = y}.indicator fun _ => (1 : ℝ) | ℱ t] =ᵐ[μ]
      fun ω => P (X t ω) y) (t : ℕ) :
    μ[fun ω => V (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => ∑ y, P (X t ω) y * V y := by
  classical
  have hdecomp : (fun ω => V (X (t + 1) ω)) =
      ∑ y, V y • {ω | X (t + 1) ω = y}.indicator fun _ => (1 : ℝ) := by
    funext ω
    simp [Finset.sum_apply, Set.indicator_apply]
  have hint : ∀ y, Integrable ({ω | X (t + 1) ω = y}.indicator fun _ => (1 : ℝ)) μ := fun y =>
    (integrable_const (1 : ℝ)).indicator
      (((hX (t + 1)).mono (ℱ.le (t + 1)) le_rfl) (measurableSet_singleton y))
  rw [hdecomp]
  have hsum := condExp_finsetSum (s := Finset.univ)
    (fun y _ => (hint y).smul (V y)) (ℱ t) (μ := μ)
  have hall := ae_all_iff.2 fun y => (condExp_smul (V y) _ (ℱ t) (μ := μ)).trans
    ((hmarkov t y).const_smul (V y))
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [h2 y]
  simp [mul_comm]

end CSLibExtTest.Algorithms.Lean.MDP.PathwiseLSTDFiniteSample
