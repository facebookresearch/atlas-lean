/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Matrix.Mul
import MathlibExt.LinearAlgebra.Matrix.RandomizedRangeFinderSpectral
import MathlibExt.Probability.GaussianLipschitzConcentration

/-!
# Upper tail of the largest singular value of a Gaussian matrix

The Euclidean operator norm is 1-Lipschitz in the vector of matrix entries equipped with the
Frobenius norm. Gaussian concentration around the mean, together with the expected operator-norm
bound `ProbabilityTheory.integral_norm_standardGaussianMatrix_le`, gives the one-sided tail.
-/

open MeasureTheory ProbabilityTheory Matrix Real

namespace MathlibExt.Probability.GaussianRandomMatrixWanted

noncomputable section

private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

private abbrev op {n d : ℕ} (z : E (n * d)) : E d →L[ℝ] E n :=
  (Matrix.toEuclideanLin (Matrix.of fun i j => z (finProdFinEquiv (i, j)))).toContinuousLinearMap

-- Cauchy–Schwarz on each row bounds the operator norm by the Frobenius norm.
private lemma op_le_frobenius {n d : ℕ} (z : E (n * d)) : ‖op z‖ ≤ ‖z‖ := by
  refine (op z).opNorm_le_bound (norm_nonneg _) fun u => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq u]
  change (∑ i, (∑ j, z (finProdFinEquiv (i, j)) * u j) ^ 2) ≤ ‖z‖ ^ 2 * ∑ j, u j ^ 2
  have hz : (∑ i : Fin n, ∑ j : Fin d, z (finProdFinEquiv (i, j)) ^ 2) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Fintype.sum_prod_type] using finProdFinEquiv.sum_comp (fun k => z k ^ 2)
  calc
    _ ≤ ∑ i : Fin n, (∑ j, z (finProdFinEquiv (i, j)) ^ 2) * ∑ j, u j ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = _ := by rw [← Finset.sum_mul, hz]

private lemma norm_op_lipschitz {n d : ℕ} : LipschitzWith 1 (fun z : E (n * d) => ‖op z‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have he : op x - op y = op (x - y) := by
    apply ContinuousLinearMap.ext
    intro u
    ext i
    change (∑ j, x (finProdFinEquiv (i, j)) * u j) - (∑ j, y (finProdFinEquiv (i, j)) * u j) =
      ∑ j, (x (finProdFinEquiv (i, j)) - y (finProdFinEquiv (i, j))) * u j
    simp only [sub_mul, Finset.sum_sub_distrib]
  exact (abs_norm_sub_norm_le _ _).trans (he.symm ▸ op_le_frobenius (x - y))

private abbrev flatten {n d : ℕ} (x : Fin n × Fin d → ℝ) : E (n * d) :=
  WithLp.toLp 2 (x ∘ finProdFinEquiv.symm)

private lemma flatten_law (n d : ℕ) : HasLaw (flatten (n := n) (d := d))
    (stdGaussian (E (n * d))) (Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 1) := by
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  have hp := measurePreserving_piCongrLeft (fun _ : Fin (n * d) => gaussianReal 0 1) e
  have hl : HasLaw (WithLp.toLp 2 : (Fin (n * d) → ℝ) → E (n * d))
      (stdGaussian (E (n * d))) (Measure.pi fun _ => gaussianReal 0 1) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have he : (fun x : Fin n × Fin d → ℝ => x ∘ e.symm) =
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) e := by
    funext x k
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply, Equiv.symm_apply_apply]
  change HasLaw ((WithLp.toLp 2) ∘ (fun x : Fin n × Fin d → ℝ => x ∘ e.symm)) _ _
  rw [he]
  exact hl.comp hp.hasLaw

private lemma op_flatten {n d : ℕ} (x : Fin n × Fin d → ℝ) :
    op (flatten x) =
      (Matrix.toEuclideanLin (Matrix.of fun i j => x (i, j))).toContinuousLinearMap := by
  apply congrArg (fun M : Matrix (Fin n) (Fin d) ℝ =>
    (Matrix.toEuclideanLin M).toContinuousLinearMap)
  ext i j
  exact congrArg x (finProdFinEquiv.symm_apply_apply (i, j))

private lemma exceedance {n d : ℕ} (x : Fin n × Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (u : Fin d → ℝ) (hu : u ≠ 0)
    (h : t ^ 2 * ∑ j, u j ^ 2 ≤ ∑ i, (Matrix.of (fun i j => x (i, j)) *ᵥ u) i ^ 2) :
    t ≤ ‖op (flatten x)‖ := by
  let U : E d := WithLp.toLp 2 u
  let L := (Matrix.toEuclideanLin (Matrix.of fun i j => x (i, j))).toContinuousLinearMap
  have hU : 0 < ‖U‖ := norm_pos_iff.mpr (fun h0 => hu (congrArg WithLp.ofLp h0))
  have hY : t * ‖U‖ ≤ ‖L U‖ := by
    apply (sq_le_sq₀ (mul_nonneg ht hU.le) (norm_nonneg _)).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact h
  rw [op_flatten]
  exact (mul_le_mul_iff_left₀ hU).mp (hY.trans (L.le_opNorm U))

/-- **Largest singular value of a standard Gaussian matrix** (Wainwright, *High-Dimensional
Statistics*, 2019, §6.2, with `Σ = I`; Vershynin, arXiv:1011.3027, Theorem 5.32 and
Proposition 5.34): if `X` is an `n × d` matrix with independent
`N(0, 1)` entries and `δ ≥ 0`, then
`P(σ_max(X) ≥ √n (1 + δ) + √d) ≤ exp (-n δ² / 2)`. -/
public theorem measureReal_sigmaMax_ge_le (n d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 1).real
        {x | ∃ u : Fin d → ℝ, u ≠ 0 ∧
          (Real.sqrt n * (1 + δ) + Real.sqrt d) ^ 2 * ∑ j, u j ^ 2 ≤
            ∑ i, (Matrix.of (fun i j => x (i, j)) *ᵥ u) i ^ 2} ≤
      Real.exp (-(n : ℝ) * δ ^ 2 / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]
    exact measureReal_le_one
  rcases eq_or_ne d 0 with rfl | hd
  · refine (measureReal_mono (s₂ := ∅) ?_).trans ?_
    · rintro x ⟨u, hu, _⟩
      exact (hu (Subsingleton.elim _ _)).elim
    · rw [measureReal_empty]
      exact (Real.exp_pos _).le
  let t := sqrt n * (1 + δ) + sqrt d
  let s := sqrt n * δ
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : 0 ≤ s := mul_nonneg (sqrt_nonneg _) hδ
  let μ := stdGaussian (E (n * d))
  let f := fun z : E (n * d) => ‖op z‖
  have hf : LipschitzWith 1 f := norm_op_lipschitz
  have hc := (HighDimensionalStatisticsWanted.lipschitz_concentration_stdGaussian hf).1
  have htail := hc.measure_ge_le hs
  have hw : (∫ z, f z ∂μ) ≤ sqrt n + sqrt d := by
    rw [← (flatten_law n d).integral_comp hf.continuous.aestronglyMeasurable]
    change (∫ x, ‖op (flatten x)‖ ∂_) ≤ _
    simp_rw [op_flatten]
    exact integral_norm_standardGaussianMatrix_le n d
  have hm := (flatten_law n d).measureReal_eq (p := fun z => s ≤ f z - ∫ y, f y ∂μ)
    (measurableSet_le measurable_const (hf.continuous.measurable.sub measurable_const))
  refine (measureReal_mono (s₂ := {x | s ≤ f (flatten x) - ∫ y, f y ∂μ}) ?_).trans ?_
  · rintro x ⟨u, hu, hx⟩
    have hh : t ≤ f (flatten x) := exceedance x ht u hu hx
    change s ≤ f (flatten x) - _
    dsimp only [s, t] at *
    linarith
  · rw [hm]
    refine htail.trans_eq ?_
    congr 1
    simp only [one_pow, NNReal.coe_one, mul_one, s, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring

end

end MathlibExt.Probability.GaussianRandomMatrixWanted
