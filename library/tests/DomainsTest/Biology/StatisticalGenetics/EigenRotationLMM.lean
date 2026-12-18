/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.EigenRotationLMM
public import Domains.Biology.StatisticalGenetics.GREMLREML
import Mathlib.Tactic.NormNum

/-!
# Tests for the eigen-rotation of the linear mixed model

Every positive semidefinite relatedness matrix has an eigendecomposition
$K = U \operatorname{diag}(d) U^\top$ with $U^\top U = I_n$ and $d_i \ge 0$, by
`GREMLREML.exists_isSpectralContrast`, so the hypotheses of the module's theorems can be met. One
observation with $d = 0$, $\tilde y = 1$, no fixed effects and $\tau = 2\pi$ has rotated
log-likelihood $-\pi$. For $\lambda = 0$ and $\tau = 1$ the rotated errors are standard Gaussian.
Outside the column space of the design the likelihood has a maximizer for each variance ratio;
inside it has none.
-/

@[expose] public section

set_option autoImplicit false

namespace DomainsTest.Biology.StatisticalGenetics.EigenRotationLMM

open Matrix MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.EigenRotationLMM
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares (glsMatrix)

/-- Every positive semidefinite matrix has an eigendecomposition $K = U \operatorname{diag}(d)
U^\top$ with $U^\top U = I_n$ and nonnegative $d_i$, from the diagonalizing contrasts of GREML. -/
example {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Uᵀ * U = 1 ∧ K = U * diagonal d * Uᵀ ∧ ∀ i, 0 ≤ d i := by
  obtain ⟨Q, d, hQ1, hQ2, hB, hd⟩ :=
    MathlibExt.Biology.StatisticalGenetics.GREMLREML.exists_isSpectralContrast
      (X := (0 : Matrix (Fin n) (Fin 0) ℝ)) (A := (1 : Matrix (Fin n) (Fin n) ℝ))
      (isHermitian_iff_isSymm.mp hK.isHermitian) (by simp) (by simp) (by simp)
  have h := hB.mul_mul_transpose
  simp only [Matrix.mul_one] at h
  refine ⟨Qᵀ, d, by rw [transpose_transpose, hQ1], ?_, hd hK⟩
  calc K = (Qᵀ * Q) * K * (Qᵀ * Q) := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    _ = Qᵀ * (Q * K * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    _ = Qᵀ * diagonal d * Qᵀᵀ := by rw [h, transpose_transpose]

/-- One observation, $d = 0$, $\tilde y = 1$, no fixed effects and $\tau = 2\pi$: the rotated
log-likelihood is $\frac12 \log 1 - \frac12 \log 1 - \pi \cdot 1 = -\pi$. -/
example : rotatedLogLik ![0] ![1] (0 : Matrix (Fin 1) (Fin 0) ℝ) 1 ![] (2 * Real.pi) =
    -Real.pi := by
  simp [rotatedLogLik]

/-- For $\lambda = 0$ and $\tau = 1$ the rotated errors are standard Gaussian. -/
example {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef) {u ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hum : AEMeasurable u P) (hεm : AEMeasurable ε P)
    (hu : P.map u = multivariateGaussian 0 ((0 / 1 : ℝ) • K))
    (hε : P.map ε = multivariateGaussian 0 ((1 / 1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (hind : u ⟂ᵢ[P] ε) :
    P.map (fun ω => toEuclideanCLM (𝕜 := ℝ) Uᵀ (u ω + ε ω)) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [(map_rotate_eq_multivariateGaussian hU hK hpsd le_rfl one_pos hum hεm hu hε hind
    (0 : Matrix (Fin n) (Fin 0) ℝ) 0).2]
  simp

/-- Outside the column space of a full-rank design the rotated log-likelihood has a maximizer over
the fixed effects and $\tau > 0$, for each variance ratio $\lambda \ge 0$. -/
example {n p : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    {X : Matrix (Fin n) (Fin p) ℝ} (hX : Function.Injective X.mulVec) {y : Fin n → ℝ}
    (hy : y ∉ Set.range X.mulVec) :
    ∃ b τ, 0 < τ ∧ ∀ b' τ', 0 < τ' →
      rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b' τ' ≤
        rotatedLogLik d (Uᵀ *ᵥ y) (Uᵀ * X) lam b τ := by
  obtain ⟨hpos, -, hmax⟩ := rotatedLogLik_le_wls hU hK hpsd hlam hX hy rfl rfl
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd ⟨0, Subsingleton.elim _ _⟩ hy
    · exact_mod_cast h
  exact ⟨_, _, div_pos hn hpos, fun b' τ' hτ' => (hmax b' τ' hτ').1⟩

/-- Inside the column space, with at least one observation, there is no maximizer. -/
example {n p : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hU : Uᵀ * U = 1)
    (hK : K = U * diagonal d * Uᵀ) (hpsd : K.PosSemidef) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : Function.Injective X.mulVec) (hn : 0 < n) (b₀ : Fin p → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ¬ ∃ b τ, 0 < τ ∧ ∀ b' τ', 0 < τ' →
      rotatedLogLik d (Uᵀ *ᵥ (X *ᵥ b₀)) (Uᵀ * X) lam b' τ' ≤
        rotatedLogLik d (Uᵀ *ᵥ (X *ᵥ b₀)) (Uᵀ * X) lam b τ :=
  ((rss_eq_zero_iff_mem_range hU hK hpsd hX (X *ᵥ b₀) (fun _ => rfl)).2.2 hn b₀ rfl lam
    hlam).2

end DomainsTest.Biology.StatisticalGenetics.EigenRotationLMM
