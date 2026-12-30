/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskMoments
public import Mathlib.LinearAlgebra.Vandermonde
import MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hankel determinants as weighted disk moments

Integrate a squared Vandermonde against weighted derivative moduli on the disk.
A product bound with one integrable factor per point separates the integrals.
-/

public section

open Metric Set MeasureTheory Real
open scoped ComplexConjugate
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)
open MathlibExt.NumberTheory.SchinzelZassenhaus.HankelBound (andreief)

namespace Complex

variable {f : ℂ → ℂ} {k m : ℕ} {R : ℝ}

private lemma moment_integral_bound {x φ : ℂ → ℂ} (hx : Measurable x)
    (hX : ∀ z, ‖x z‖ ≤ 1) (hφ : IntegrableOn φ (closedBall 0 R))
    {d : ℂ → ℝ} (hd : IntegrableOn d (closedBall 0 R)) {V : ℝ}
    (h : ∀ t : Fin k → ℂ, (∀ i, ‖t i‖ ≤ R) →
      ‖(Matrix.vandermonde fun i => x (t i)).det‖ ^ 2 * ∏ i, ‖φ (t i)‖ ≤ V * ∏ i, d (t i)) :
    ‖(Matrix.of fun i j : Fin k => ∫ z in closedBall (0 : ℂ) R,
      x z ^ ((i : ℕ) + j) * φ z).det‖ ≤ V * (∫ z in closedBall (0 : ℂ) R, d z) ^ k := by
  let μ := volume.restrict (closedBall (0 : ℂ) R)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact
    (isCompact_closedBall _ _).measure_lt_top⟩
  have hi : Integrable (fun t : Fin k → ℂ => V * ∏ i, d (t i)) (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (f := fun _ => d) (fun _ => hd)).const_mul _
  have he : ∀ᵐ t : Fin k → ℂ ∂Measure.pi (fun _ => μ), ∀ i, t i ∈ closedBall (0 : ℂ) R :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ => μ) i).ae
      (ae_restrict_mem measurableSet_closedBall)
  have hk : 1 ≤ ‖(k.factorial : ℂ)‖ := by
    rw [Complex.norm_natCast]; exact_mod_cast k.factorial_pos
  refine (le_mul_of_one_le_left (norm_nonneg _) hk).trans ?_
  rw [← norm_mul, andreief k hx hX hφ]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [he] with t ht
    rw [norm_mul, norm_pow, norm_prod]
    exact h t (fun i => mem_closedBall_zero_iff.mp (ht i))
  · rw [integral_const_mul, integral_fintype_prod_eq_pow, Fintype.card_fin]

/-- Factor the row and column powers of the disk radius out of a matrix of moments. -/
private lemma factor_moments (hf : DifferentiableOn ℂ f (ball 0 1)) (hR : 0 < R) (hr : R < 1)
    (m k : ℕ) :
    let X := (closedBall (0 : ℂ) R).indicator (fun z => conj z)
    let W := fun z => deriv f z * conj z ^ m
    let A := Matrix.of fun i j : Fin k => taylorCoeff f (m + 1 + i + j)
    let b := fun i : Fin k => (π : ℂ) * (R : ℂ) ^ (2 * (m + 1 + i))
    let c := fun i : Fin k => (R : ℂ) ^ (2 * (i : ℕ))
    (Matrix.of fun i j : Fin k => ∫ z in closedBall (0 : ℂ) R,
      X z ^ ((i : ℕ) + j) * W z).det = (∏ i, b i) * ((∏ i, c i) * A.det) := by
  intro X W A b c
  rw [← Matrix.det_mul_row, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have he : (∫ z in closedBall (0 : ℂ) R, X z ^ ((i : ℕ) + j) * W z) =
      ∫ z in closedBall (0 : ℂ) R, deriv f z * conj z ^ (m + i + j) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    simp only [X, W, indicator_of_mem hz, pow_add]
    ring
  rw [he, integral_deriv_mul_conj_pow hf hR.le hr, real_smul, ofReal_mul, ofReal_pow,
    show m + i + j + 1 = m + 1 + i + j by omega]
  simp only [A, b, c, Matrix.of_apply, mul_add, pow_add]
  ring

/-- Let `f` be holomorphic on the open unit disk and `0 < R < 1`. Let `d` be integrable
on the closed disk of radius `R` about zero. For natural `k, m` and real `V`, suppose
that for every `k`-tuple in that closed disk the squared modulus of the Vandermonde
determinant of the conjugates times the product of `‖f'(tᵢ)‖ ‖tᵢ‖^m` is at most
`V` times the product of `d(tᵢ)`. Then the modulus of the Hankel determinant with
Taylor indices `m + 1 + i + j` for `0 ≤ i,j < k`, multiplied by
`(π R^(2(m + 1 + 2k)))^k`, is at most `V` times the `k`th power of the integral
of `d` over that disk. -/
theorem norm_det_taylor_le_of_majorant (hf : DifferentiableOn ℂ f (ball 0 1))
    (hR : 0 < R) (hr : R < 1) {d : ℂ → ℝ} (hd : IntegrableOn d (closedBall 0 R)) {V : ℝ}
    (h : ∀ t : Fin k → ℂ, (∀ i, ‖t i‖ ≤ R) →
      ‖(Matrix.vandermonde fun i => conj (t i)).det‖ ^ 2 *
        (∏ i, (‖deriv f (t i)‖ * ‖t i‖ ^ m)) ≤ V * ∏ i, d (t i)) :
    (π * R ^ (2 * (m + 1 + 2 * k))) ^ k *
      ‖(Matrix.of fun i j : Fin k => taylorCoeff f (m + 1 + i + j)).det‖ ≤
        V * (∫ z in closedBall (0 : ℂ) R, d z) ^ k := by
  let X := (closedBall (0 : ℂ) R).indicator (fun z => conj z)
  let W := fun z => deriv f z * conj z ^ m
  have hx : Measurable X := continuous_conj.measurable.indicator measurableSet_closedBall
  have hX (z : ℂ) : ‖X z‖ ≤ 1 := by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [show X z = conj z from indicator_of_mem hz _, norm_conj]
      exact (mem_closedBall_zero_iff.mp hz).trans hr.le
    · simp [X, hz]
  have hw : IntegrableOn W (closedBall 0 R) := by
    have ht := (hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hr)
    exact (ht.mul (continuous_conj.continuousOn.pow m)).integrableOn_compact
      (isCompact_closedBall _ _)
  have H : ‖(Matrix.of fun i j : Fin k => ∫ z in closedBall (0 : ℂ) R,
      X z ^ ((i : ℕ) + j) * W z).det‖ ≤ V * (∫ z in closedBall (0 : ℂ) R, d z) ^ k := by
    refine moment_integral_bound hx hX hw hd fun t ht => ?_
    have he (i : Fin k) : X (t i) = conj (t i) :=
      indicator_of_mem (mem_closedBall_zero_iff.mpr (ht i)) _
    simpa only [he, W, norm_mul, norm_pow, norm_conj] using h t ht
  have he := factor_moments hf hR hr m k
  dsimp only at he
  unfold X W at H
  rw [he, norm_mul, norm_mul, ← mul_assoc, norm_prod, norm_prod, ← Finset.prod_mul_distrib] at H
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) H
  have hprod : (π * R ^ (2 * (m + 1 + 2 * k))) ^ k =
      ∏ _ : Fin k, (π * R ^ (2 * (m + 1 + 2 * k))) := by simp
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [norm_mul, norm_pow, norm_pow, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos pi_pos, abs_of_pos hR, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.le hr.le (by omega)) pi_pos.le

end Complex
