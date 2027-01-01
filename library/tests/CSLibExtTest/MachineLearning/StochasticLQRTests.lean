/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticLQR

/-!
# Tests for the linear quadratic regulator with additive noise

* Without noise (`w = 0`, so `W = 0`), `integral_noisy_bellmanCost` is `main`'s completion of
  squares, `bellmanCost_eq_add` with `bellmanCost_neg_gain`.
* The scalar system `a = b = q = r = M = 1` with noise variance `s`: at the noiseless optimal
  control `u = -x/2` the expected one-step cost is `(3/2) x² + s`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory CSLibExt.MachineLearning.LinearQuadraticRegulator
  CSLibExt.MachineLearning.StochasticLQR

namespace CSLibExtTest.MachineLearning.StochasticLQR

/-- Without noise the identity is `main`'s completion of squares: for symmetric `M` and `R`
with `R + Bᵀ M B` invertible, `bellmanCost x u = xᵀ (riccatiMap M) x + (u + K x)ᵀ S (u + K x)`. -/
example {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] {A : Matrix σ σ ℝ}
    {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} {M : Matrix σ σ ℝ} (hM : Mᵀ = M)
    (hR : Rᵀ = R) (hS : IsUnit (R + Bᵀ * M * B).det) (x : σ → ℝ) (u : ι → ℝ) :
    bellmanCost A B Q R M x u =
      x ⬝ᵥ (riccatiMap A B Q R M *ᵥ x) +
        (u + riccatiGain A B R M *ᵥ x) ⬝ᵥ ((R + Bᵀ * M * B) *ᵥ (u + riccatiGain A B R M *ᵥ x)) := by
  have h := integral_noisy_bellmanCost (μ := Measure.dirac ()) (w := fun _ => (0 : σ → ℝ))
    (W := 0) (A := A) (B := B) (Q := Q) hM hR hS (fun _ => MemLp.zero) (fun _ => by simp)
    (fun i j => by simp) x u
  simpa [bellmanCost] using h

/-- The scalar system `a = b = q = r = M = 1` with noise of variance `s`: at the control
`u = -x/2`, the noiseless optimal control, the expected one-step cost is `(3/2) x² + s`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Fin 1 → ℝ} (hw : ∀ i, MemLp (fun ω => w ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0) {s : ℝ}
    (hs : cov[fun ω => w ω 0, fun ω => w ω 0; μ] = s) (x : Fin 1 → ℝ) :
    ∫ ω, (x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) +
        (-(1 / 2 : ℝ) • x) ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (-(1 / 2 : ℝ) • x)) +
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (-(1 / 2 : ℝ) • x) + w ω) ⬝ᵥ
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (-(1 / 2 : ℝ) • x) + w ω))) ∂μ =
      3 / 2 * x 0 ^ 2 + s := by
  have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ * 1 * 1)⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    norm_num
  have hS : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1ᵀ * 1 * 1).det := by
    simp
  have h := integral_noisy_bellmanCost (A := 1) (B := 1) (Q := 1) (R := 1) (M := 1)
    (by simp) (by simp) hS hw hmean (W := s • 1)
    (fun i j => by fin_cases i; fin_cases j; simp [hs]) x (-(1 / 2 : ℝ) • x)
  rw [h, riccatiMap, riccatiGain, hinv]
  simp [dotProduct, Matrix.mulVec]
  ring

end CSLibExtTest.MachineLearning.StochasticLQR
