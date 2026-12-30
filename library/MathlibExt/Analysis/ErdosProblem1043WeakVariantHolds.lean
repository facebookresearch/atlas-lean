/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1043.lean` (google-deepmind/formal-conjectures, commit
f87fce5f938c694fd9bae38ce737f8d16415a1f5):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Analysis.ErdosProblem1043
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# A projection of a polynomial sublevel set of length at most 3.3

For every monic complex polynomial `f` of degree at least `1`, one of the orthogonal projections
of `{z : |f(z)| ≤ 1}` onto real lines through the origin has one-dimensional Hausdorff measure at
most `3.3`. The proof shows that the line can be taken to be the real or the imaginary axis.

## Main definitions

* `MathlibExt.Analysis.ErdosProblem1043Wanted.weakVariant`: the statement.

## Main results

* `MathlibExt.Analysis.ErdosProblem1043Wanted.weakVariant_holds`: the statement holds.

## Proof

Suppose that the projections of `E = {z : |f(z)| ≤ 1}` onto both axes are longer than `3.3`.

* Collapsing the gaps of the two projections and rescaling gives a map `S` from `E` to the square
  `[-1, 1] × [-1, 1]` with `(33 / 20) * |S z - S w| ≤ |z - w|`, and the compact image `K = S(E)`
  has the whole segment `[-1, 1]` as its projection onto each axis.
* A Vandermonde determinant in the monic polynomials `X ^ (i % n) * f ^ (i / n)`, where `n` is the
  degree of `f`, bounds the product of the distances between `N` points of `E` by `N! * C ^ N`.
  Averaging the logarithm of this bound over independent points shows that a probability measure
  on `K` for which `log |z - w|` is integrable and the diagonal is null has
  `∫∫ log |z - w| ≤ -log (33 / 20)`.
* The arcsine law on `[-1, 1]`, the law of the cosine of a uniform angle, lifts to `K` along each
  of the two axes. For the mean of the two lifts, the cosine moments of `s ↦ log |cos s - b|`, the
  bound `log |u| + d ^ 2 / 16 ≤ log (u ^ 2 + d ^ 2) / 2` for `0 < |u| ≤ 2` and `|d| ≤ 2`, and a
  weighted arithmetic-geometric mean inequality give
  `∫∫ log |z - w| ≥ (7 / 64 - 3 * log 2) / 4`.

The two bounds together give `4 * log (33 / 20) ≤ 3 * log 2 - 7 / 64`, which is false.

Source: Source record `FC-ErdosProblem1043`, ported from FormalConjectures
`ErdosProblems/1043.lean` (`theorem erdos_1043` and its weak variant) and checked against
erdosproblems.com/1043; Ch. Pommerenke [Po61] (not read; unverified).
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace MathlibExt.Analysis.ErdosProblem1043Wanted

/-- **Projection bound 3.3 for polynomial sublevel sets.**
The statement that, for every monic polynomial $f \in \mathbb{C}[X]$ of degree at least $1$ there
exists a unit complex number $u$, $|u| = 1$, such that the orthogonal projection of
$\{ z \in \mathbb{C} : |f(z)| \le 1 \}$ onto the real line $\mathbb{R}u$ has one-dimensional
Hausdorff measure at most $3.3$.

Source: Per Erdős Problems #1043 (erdosproblems.com/1043, https://www.erdosproblems.com/1043,
read 28 November 2026), Ch. Pommerenke [Po61] proved that for every monic non-constant $f$ there
is a line onto which the projection of $\{ z : |f(z)| \le 1 \}$ has measure at most $3.3$. -/
def weakVariant : Prop :=
  ∀ (f : ℂ[X]), f.Monic → f.degree ≥ 1 →
    ∃ (u : ℂ), ‖u‖ = 1 ∧
    projectionLength f u ≤ 3.3

section Helpers

open Set
open scoped Real Interval

/-- The product of the distances between `N` points of the sublevel set of a monic polynomial of
degree `n` is at most `N! * (R ^ n) ^ N` when the set lies in the disc of radius `R ≥ 1`. -/
private lemma prod_dist_le {f : ℂ[X]} (hf : f.Monic) (hn : 0 < f.natDegree) {R : ℝ}
    (hR₁ : 1 ≤ R) (hR : ∀ z ∈ levelSet f, ‖z‖ ≤ R) (N : ℕ) (z : Fin N → ℂ)
    (hz : ∀ i, z i ∈ levelSet f) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ ≤
      (N.factorial : ℝ) * (R ^ f.natDegree) ^ N := by
  let p : Fin N → ℂ[X] := fun i ↦ X ^ ((i : ℕ) % f.natDegree) * f ^ ((i : ℕ) / f.natDegree)
  have hmon : ∀ i, (p i).Monic := fun i ↦ (monic_X_pow _).mul (hf.pow _)
  have hdeg : ∀ i, (p i).natDegree = i := fun i ↦ by
    rw [(monic_X_pow _).natDegree_mul (hf.pow _), natDegree_X_pow, hf.natDegree_pow]
    exact Nat.mod_add_div' _ _
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z p hdeg hmon
  rw [Matrix.det_vandermonde] at h
  have hentry : ∀ i j, IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
      ((Matrix.of fun i j ↦ (p j).eval (z i)) i j) ≤ R ^ f.natDegree := by
    intro i j
    change ‖(p j).eval (z i)‖ ≤ _
    rw [eval_mul, eval_pow, eval_X, eval_pow, norm_mul, norm_pow, norm_pow]
    have h₁ : ‖z i‖ ^ ((j : ℕ) % f.natDegree) ≤ R ^ f.natDegree :=
      (pow_le_pow_left₀ (norm_nonneg _) (hR _ (hz i)) _).trans
        (pow_le_pow_right₀ hR₁ (Nat.mod_lt _ hn).le)
    have h₂ : ‖f.eval (z i)‖ ^ ((j : ℕ) / f.natDegree) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (hz i)
    simpa using mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₂ := Matrix.det_le hentry
  rw [← h] at h₂
  have h₃ : ‖∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i)‖ ≤
      (Fintype.card (Fin N)).factorial • (R ^ f.natDegree) ^ Fintype.card (Fin N) := h₂
  simpa [norm_prod, nsmul_eq_mul] using h₃

private lemma sum_card_Ioi (N : ℕ) :
    ∑ i : Fin N, ((Finset.Ioi i).card : ℝ) = N * (N - 1) / 2 := by
  have h : ∑ i : Fin N, (Finset.Ioi i).card = ∑ i ∈ Finset.range N, i := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ N - 1 - i) N]
    exact Finset.sum_range_reflect (fun i ↦ i) N
  rw [← Nat.cast_sum, h, eq_div_iff two_ne_zero]
  rcases N with _ | N
  · simp
  · have := Finset.sum_range_id_mul_two (N + 1)
    have h' := congrArg (Nat.cast (R := ℝ)) this
    push_cast at h' ⊢
    simpa using h'

/-- Two distinct coordinates of a product probability measure are independent. -/
private lemma measurePreserving_pair {N : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (fun ω : Fin N → ℂ ↦ (ω i, ω j)) (Measure.pi fun _ ↦ μ) (μ.prod μ) := by
  refine ⟨by fun_prop, ?_⟩
  have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ x ↦ x)
    (fun _ ↦ aemeasurable_id)).indepFun hij
  have h := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hind
  rw [h]
  congr 1
  · exact (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq
  · exact (measurePreserving_eval (fun _ : Fin N ↦ μ) j).map_eq

/-- If the distances between `N` points of `K`, scaled by `ℓ`, have product at most `N! * C ^ N`,
then `log |z - w|` has integral at most `-log ℓ` for every probability measure on `K` for which it
is integrable and the diagonal is null. -/
private lemma energy_le {K : Set ℂ} {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 < C)
    (hK : ∀ (N : ℕ) (w : Fin N → ℂ), (∀ i, w i ∈ K) →
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (ℓ * ‖w j - w i‖) ≤ (N.factorial : ℝ) * C ^ N)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ K)
    (hint : Integrable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖) (μ.prod μ))
    (hne : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) :
    ∫ p, Real.log ‖p.1 - p.2‖ ∂μ.prod μ ≤ -Real.log ℓ := by
  set I := ∫ p, Real.log ‖p.1 - p.2‖ ∂μ.prod μ with hI
  have key : ∀ N : ℕ, 0 < N →
      (N : ℝ) * (N - 1) / 2 * (Real.log ℓ + I) ≤ N * (Real.log N + Real.log C) := by
    intro N hN
    let P : Measure (Fin N → ℂ) := Measure.pi fun _ ↦ μ
    have hmem : ∀ᵐ ω ∂P, ∀ i, ω i ∈ K := ae_all_iff.2 fun i ↦
      (measurePreserving_eval (fun _ : Fin N ↦ μ) i).quasiMeasurePreserving.ae hμ
    have hdist : ∀ᵐ ω ∂P, ∀ i, ∀ j, i < j → ω j ≠ ω i := by
      refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
      by_cases hij : i < j
      · filter_upwards [(measurePreserving_pair μ hij.ne').quasiMeasurePreserving.ae hne]
          with ω hω _ using hω
      · exact Filter.Eventually.of_forall fun ω h ↦ absurd h hij
    have hpt : ∀ᵐ ω ∂P, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        (Real.log ℓ + Real.log ‖ω j - ω i‖) ≤ N * (Real.log N + Real.log C) := by
      filter_upwards [hmem, hdist] with ω h₁ h₂
      have hpos : ∀ i, ∀ j ∈ Finset.Ioi i, 0 < ℓ * ‖ω j - ω i‖ := fun i j hj ↦
        mul_pos hℓ (norm_pos_iff.2 (sub_ne_zero.2 (h₂ i j (Finset.mem_Ioi.1 hj))))
      have hsum : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (Real.log ℓ + Real.log ‖ω j - ω i‖) =
          Real.log (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (ℓ * ‖ω j - ω i‖)) := by
        rw [Real.log_prod fun i _ ↦ (Finset.prod_pos (hpos i)).ne']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.log_prod fun j hj ↦ (hpos i j hj).ne']
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Real.log_mul hℓ.ne' (right_ne_zero_of_mul (hpos i j hj).ne')]
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hle : (N.factorial : ℝ) * C ^ N ≤ (N * C) ^ N := by
        rw [mul_pow]
        gcongr
        exact_mod_cast Nat.factorial_le_pow N
      rw [hsum, ← Real.log_mul hN'.ne' hC.ne', ← Real.log_pow]
      exact Real.log_le_log (Finset.prod_pos fun i _ ↦ Finset.prod_pos (hpos i))
        ((hK N ω h₁).trans hle)
    have hterm : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i,
        Integrable (fun ω : Fin N → ℂ ↦ Real.log ℓ + Real.log ‖ω j - ω i‖) P := fun i j hj ↦
      (integrable_const _).add ((measurePreserving_pair μ
        (Finset.mem_Ioi.1 hj).ne').integrable_comp_of_integrable hint)
    have hval : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i,
        ∫ ω, (Real.log ℓ + Real.log ‖ω j - ω i‖) ∂P = Real.log ℓ + I := fun i j hj ↦ by
      have hmp := measurePreserving_pair μ (Finset.mem_Ioi.1 hj).ne'
      have hi : Integrable (fun ω : Fin N → ℂ ↦ Real.log ‖ω j - ω i‖) P :=
        hmp.integrable_comp_of_integrable hint
      rw [integral_add (integrable_const _) hi]
      congr 1
      · simp
      · rw [hI, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)]
    have hmono := integral_mono_ae (μ := P)
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ (hterm i))
      (integrable_const _) hpt
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ (hterm i)] at hmono
    simp_rw [integral_finsetSum _ (hterm _)] at hmono
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hval i)] at hmono
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, sum_card_Ioi, integral_const,
      probReal_univ, one_smul] at hmono
    exact hmono
  by_contra! hcon
  have hδ : 0 < Real.log ℓ + I := by linarith
  set δ := Real.log ℓ + I
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < δ / 8 by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hlog)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 * (Real.log C + δ) / δ)
  let N := max (max N₀ N₁) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h₁ : Real.log N ≤ δ / 8 * N := by
    have := hN₀ N ((le_max_left _ _).trans (le_max_left _ _))
    simp only [id, Real.norm_eq_abs, abs_of_pos hNpos] at this
    exact (le_abs_self _).trans this
  have h₂ : 8 * (Real.log C + δ) < δ * N := by
    have : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_max_right N₀ N₁).trans (le_max_left _ _)
    rw [div_lt_iff₀ hδ] at hN₁
    nlinarith
  have h₃ := key N hN1
  have h₄ : ((N : ℝ) - 1) / 2 * δ ≤ Real.log N + Real.log C := by
    refine le_of_mul_le_mul_left ?_ hNpos
    calc (N : ℝ) * (((N : ℝ) - 1) / 2 * δ) = N * (N - 1) / 2 * δ := by ring
      _ ≤ _ := h₃
  nlinarith

/-- Weighted arithmetic-geometric mean inequality in logarithmic form. -/
private lemma log_add_sq_ge {u v k : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hk : |k| < 1) :
    (1 + k) * Real.log |u| + (1 - k) * Real.log |v| + Real.log 2 - k ^ 2 ≤
      Real.log (u ^ 2 + v ^ 2) := by
  obtain ⟨hk₁, hk₂⟩ := abs_lt.1 hk
  have hp : 0 < 1 + k := by linarith
  have hq : 0 < 1 - k := by linarith
  have hu2 : 0 < u ^ 2 := by positivity
  have hv2 : 0 < v ^ 2 := by positivity
  set y := u ^ 2 + v ^ 2 with hy
  have hy0 : 0 < y := by positivity
  have e₁ : Real.log (2 * u ^ 2 / ((1 + k) * y)) =
      Real.log 2 + 2 * Real.log |u| - Real.log (1 + k) - Real.log y := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hu2.ne',
      Real.log_mul hp.ne' hy0.ne', Real.log_pow, Real.log_abs]
    push_cast; ring
  have e₂ : Real.log (2 * v ^ 2 / ((1 - k) * y)) =
      Real.log 2 + 2 * Real.log |v| - Real.log (1 - k) - Real.log y := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hv2.ne',
      Real.log_mul hq.ne' hy0.ne', Real.log_pow, Real.log_abs]
    push_cast; ring
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 2 * u ^ 2 / ((1 + k) * y) by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < 2 * v ^ 2 / ((1 - k) * y) by positivity)
  have h₃ := Real.log_le_sub_one_of_pos hp
  have h₄ := Real.log_le_sub_one_of_pos hq
  rw [e₁] at h₁
  rw [e₂] at h₂
  have m₁ := mul_le_mul_of_nonneg_left h₁ hp.le
  have m₂ := mul_le_mul_of_nonneg_left h₂ hq.le
  have m₃ := mul_le_mul_of_nonneg_left h₃ hp.le
  have m₄ := mul_le_mul_of_nonneg_left h₄ hq.le
  have s₁ : (1 + k) * (2 * u ^ 2 / ((1 + k) * y) - 1) +
      (1 - k) * (2 * v ^ 2 / ((1 - k) * y) - 1) = 0 := by
    field_simp
    rw [hy]; ring
  nlinarith

/-- A transversal displacement `d` increases the logarithm of a distance `|u|` by at least
`d ^ 2 / 16`, when both are at most `2`. -/
private lemma half_log_add_sq_ge {u d : ℝ} (hu : u ≠ 0) (hu₂ : |u| ≤ 2) (hd : |d| ≤ 2) :
    Real.log |u| + d ^ 2 / 16 ≤ 1 / 2 * Real.log (u ^ 2 + d ^ 2) := by
  have hu2 : 0 < u ^ 2 := by positivity
  have hy : 0 < u ^ 2 + d ^ 2 := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hu2)
  rw [Real.log_div hy.ne' hu2.ne', Real.log_pow, inv_div] at h
  have hu4 : u ^ 2 ≤ 4 := by nlinarith [sq_abs u, abs_nonneg u]
  have hd4 : d ^ 2 ≤ 4 := by nlinarith [sq_abs d, abs_nonneg d]
  have h₂ : d ^ 2 / 8 ≤ 1 - u ^ 2 / (u ^ 2 + d ^ 2) := by
    rw [one_sub_div hy.ne', add_sub_cancel_left]
    gcongr
    linarith
  rw [Real.log_abs]
  push_cast at h
  linarith

/-- The periodic function `log |sin (s / 2)|`. -/
private noncomputable def logSinHalf (s : ℝ) : ℝ := Real.log |Real.sin (s / 2)|

private lemma logSinHalf_periodic : Function.Periodic logSinHalf (2 * π) := fun s ↦ by
  rw [logSinHalf, logSinHalf, show (s + 2 * π) / 2 = s / 2 + π by ring, Real.sin_add_pi, abs_neg]

private lemma intervalIntegrable_logSinHalf (a b : ℝ) :
    IntervalIntegrable logSinHalf volume a b := by
  have h : MeromorphicOn (fun s : ℝ ↦ Real.sin (s / 2)) (uIcc a b) := by
    intro s _
    exact (Real.analyticAt_sin.comp (g := Real.sin) (f := fun s : ℝ ↦ s / 2)
      (by fun_prop)).meromorphicAt
  refine h.intervalIntegrable_log.congr_ae ?_
  exact Filter.Eventually.of_forall fun s ↦ (Real.log_abs _).symm

private lemma integral_logSinHalf :
    ∫ s in (0 : ℝ)..2 * π, logSinHalf s = -(2 * π * Real.log 2) := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := 2 * π)
    (fun s ↦ Real.log |Real.sin s|) two_ne_zero
  simp only [logSinHalf]
  rw [h]
  simp only [Real.log_abs, zero_div, smul_eq_mul]
  rw [mul_div_cancel_left₀ _ two_ne_zero, integral_log_sin_zero_pi]
  ring

private lemma integral_logSinHalf_mul_sin (k : ℕ) :
    ∫ s in (0 : ℝ)..2 * π, logSinHalf s * Real.sin (k * s) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π)
    (fun s ↦ logSinHalf s * Real.sin (k * s)) (2 * π)
  have h' : ∀ s, logSinHalf (2 * π - s) * Real.sin (k * (2 * π - s)) =
      -(logSinHalf s * Real.sin (k * s)) := fun s ↦ by
    rw [logSinHalf, logSinHalf, show (2 * π - s) / 2 = π - s / 2 by ring, Real.sin_pi_sub,
      mul_sub, Real.sin_nat_mul_two_pi_sub, mul_neg]
  simp only [h', sub_self, sub_zero, intervalIntegral.integral_neg] at h
  linarith

private lemma continuous_sin_mul_log : Continuous fun s : ℝ ↦
    Real.sin (s / 2) * Real.log (Real.sin (s / 2)) :=
  Real.continuous_mul_log.comp (by fun_prop)

private lemma hasDerivAt_log_sin_half {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.sin (s / 2)))
      (Real.cos (s / 2) * (1 / 2) / Real.sin (s / 2)) s := by
  have hpos : 0 < Real.sin (s / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
  exact (((hasDerivAt_id s).div_const 2).sin).log hpos.ne'

private lemma integral_logSinHalf_mul_cos_one :
    ∫ s in (0 : ℝ)..2 * π, logSinHalf s * Real.cos s = -π := by
  have hpi := Real.pi_pos
  have hF : ∫ s in (0 : ℝ)..2 * π,
      (logSinHalf s * Real.cos s + (1 / 2 + 1 / 2 * Real.cos s)) = 0 := by
    have hc : Continuous fun s : ℝ ↦
        2 * Real.cos (s / 2) * (Real.sin (s / 2) * Real.log (Real.sin (s / 2))) :=
      (by fun_prop : Continuous fun s : ℝ ↦ 2 * Real.cos (s / 2)).mul continuous_sin_mul_log
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hc.continuousOn ?_ ?_]
    · simp [Real.sin_pi]
    · intro s hs
      have hpos : 0 < Real.sin (s / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
      have hd := (Real.hasDerivAt_sin s).mul (hasDerivAt_log_sin_half hs)
      have hsin : ∀ s : ℝ, Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := fun s ↦ by
        rw [← Real.sin_two_mul]; congr 1; ring
      have hcos : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply]
        rw [hsin x]; ring
      · rw [logSinHalf, abs_of_pos hpos, hsin s]
        field_simp
        rw [hcos]; ring
    · exact ((intervalIntegrable_logSinHalf _ _).mul_continuousOn (by fun_prop)).add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add ((intervalIntegrable_logSinHalf _ _).mul_continuousOn
    (by fun_prop)) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_cos] at hF
  simp at hF
  linarith

private lemma integral_logSinHalf_mul_cos_two :
    ∫ s in (0 : ℝ)..2 * π, logSinHalf s * Real.cos (2 * s) = -(π / 2) := by
  have hpi := Real.pi_pos
  have hcos2 : ∫ s in (0 : ℝ)..2 * π, Real.cos (2 * s) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (fun s ↦ Real.cos s) two_ne_zero, integral_cos]
    simp [show 2 * (2 * π) = 2 * π + 2 * π by ring]
  have hF : ∫ s in (0 : ℝ)..2 * π,
      (logSinHalf s * Real.cos (2 * s) +
        (1 / 4 + (1 / 2 * Real.cos s + 1 / 4 * Real.cos (2 * s)))) = 0 := by
    have hc : Continuous fun s : ℝ ↦ 2 * Real.cos (s / 2) * Real.cos s *
        (Real.sin (s / 2) * Real.log (Real.sin (s / 2))) :=
      (by fun_prop : Continuous fun s : ℝ ↦ 2 * Real.cos (s / 2) * Real.cos s).mul
        continuous_sin_mul_log
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hc.continuousOn ?_ ?_]
    · simp [Real.sin_pi]
    · intro s hs
      have hpos : 0 < Real.sin (s / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])
      have hd := ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)).mul
        (hasDerivAt_log_sin_half hs)
      have hsin : ∀ s : ℝ, Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := fun s ↦ by
        rw [← Real.sin_two_mul]; congr 1; ring
      have hcos : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · simp only [Pi.mul_apply]
        rw [hsin x]; ring
      · have hsq : Real.sin s * Real.sin s = 1 - Real.cos s ^ 2 := by
          rw [← sq, Real.sin_sq]
        have h2 : Real.sin s * Real.cos s * (Real.cos (s / 2) * (1 / 2) / Real.sin (s / 2)) =
            Real.cos (s / 2) ^ 2 * Real.cos s := by
          rw [hsin s]; field_simp
        simp only [Pi.mul_apply]
        rw [h2, logSinHalf, abs_of_pos hpos, Real.cos_two_mul, mul_neg, hsq,
          show Real.cos (s / 2) ^ 2 = (1 + Real.cos s) / 2 by rw [hcos]; ring]
        ring
    · exact ((intervalIntegrable_logSinHalf _ _).mul_continuousOn (by fun_prop)).add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add ((intervalIntegrable_logSinHalf _ _).mul_continuousOn
    (by fun_prop)) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos2,
    integral_cos] at hF
  simp at hF
  linarith

/-- The uniform probability law on the angles in `(0, 2π]`. -/
private noncomputable def angleLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

private instance instIsProbabilityMeasureAngleLaw : IsProbabilityMeasure angleLaw := by
  refine ⟨?_⟩
  have h : ENNReal.ofReal (2 * π) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [angleLaw, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel h ENNReal.ofReal_ne_top]

private lemma integral_angleLaw (g : ℝ → ℝ) :
    ∫ s, g s ∂angleLaw = (2 * π)⁻¹ * ∫ s in (0 : ℝ)..2 * π, g s := by
  rw [angleLaw, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma integrable_angleLaw {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 (2 * π)) :
    Integrable g angleLaw :=
  Integrable.smul_measure ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hg)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')

private lemma ae_volume_cos_ne {c : ℝ} (hc : |c| ≤ 1) : ∀ᵐ s : ℝ, Real.cos s ≠ c := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have hcount : {s : ℝ | Real.cos s = c}.Countable := by
    refine ((countable_range fun k : ℤ ↦ Real.arccos c - 2 * k * π).union
      (countable_range fun k : ℤ ↦ 2 * k * π - Real.arccos c)).mono fun s hs ↦ ?_
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1
      ((show Real.cos s = c from hs).trans (Real.cos_arccos hc₁ hc₂).symm)
    · exact Or.inl ⟨k, by dsimp only; rw [hk]; ring⟩
    · exact Or.inr ⟨k, by dsimp only; rw [hk]; ring⟩
  exact hcount.ae_notMem volume

private lemma ae_cos_ne {c : ℝ} (hc : |c| ≤ 1) : ∀ᵐ s ∂angleLaw, Real.cos s ≠ c :=
  Measure.ae_smul_measure (ae_restrict_of_ae (ae_volume_cos_ne hc)) _

private lemma integral_logSinHalf_shift (k : ℕ) (τ : ℝ) :
    ∫ s in (0 : ℝ)..2 * π, logSinHalf (s + τ) * Real.cos (k * s) =
      (∫ s in (0 : ℝ)..2 * π, logSinHalf s * Real.cos (k * s)) * Real.cos (k * τ) := by
  have hper : Function.Periodic (fun s ↦ logSinHalf s * Real.cos (k * (s - τ))) (2 * π) := by
    intro s
    dsimp only
    rw [logSinHalf_periodic s, show (k : ℝ) * (s + 2 * π - τ) = k * (s - τ) + k * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi]
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
    (fun s ↦ logSinHalf s * Real.cos (k * (s - τ))) τ
  simp only [add_sub_cancel_right] at h
  rw [h, zero_add, add_comm (2 * π) τ, hper.intervalIntegral_add_eq τ 0, zero_add]
  have he : ∀ s, logSinHalf s * Real.cos (k * (s - τ)) =
      logSinHalf s * Real.cos (k * s) * Real.cos (k * τ) +
        logSinHalf s * Real.sin (k * s) * Real.sin (k * τ) := fun s ↦ by
    rw [mul_sub, Real.cos_sub]; ring
  simp only [he]
  have hi := intervalIntegrable_logSinHalf 0 (2 * π)
  rw [intervalIntegral.integral_add
      ((hi.mul_continuousOn (by fun_prop)).mul_const _)
      ((hi.mul_continuousOn (by fun_prop)).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_logSinHalf_mul_sin, zero_mul, add_zero]

private lemma intervalIntegrable_log_cos_sub (b x y : ℝ) :
    IntervalIntegrable (fun s ↦ Real.log |Real.cos s - b|) volume x y := by
  have h : MeromorphicOn (fun s : ℝ ↦ Real.cos s - b) (uIcc x y) := fun s _ ↦
    (Real.analyticAt_cos.sub analyticAt_const).meromorphicAt
  exact h.intervalIntegrable_log.congr_ae
    (Filter.Eventually.of_forall fun s ↦ (Real.log_abs _).symm)

private lemma integral_log_cos_sub_mul_cos (k : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..2 * π, Real.log |Real.cos s - Real.cos t| * Real.cos (k * s) =
      Real.log 2 * (∫ s in (0 : ℝ)..2 * π, Real.cos (k * s)) +
        2 * (∫ s in (0 : ℝ)..2 * π, logSinHalf s * Real.cos (k * s)) * Real.cos (k * t) := by
  have hae : ∀ᵐ s : ℝ, s ∈ Ι (0 : ℝ) (2 * π) →
      Real.log |Real.cos s - Real.cos t| * Real.cos (k * s) =
        Real.log 2 * Real.cos (k * s) + (logSinHalf (s + t) * Real.cos (k * s) +
          logSinHalf (s + -t) * Real.cos (k * s)) := by
    filter_upwards [ae_volume_cos_ne (Real.abs_cos_le_one t)] with s hs _
    have h := Real.cos_sub_cos s t
    have hne : -2 * Real.sin ((s + t) / 2) * Real.sin ((s - t) / 2) ≠ 0 := by
      rw [← h]; exact sub_ne_zero.2 hs
    have h₁ : Real.sin ((s + t) / 2) ≠ 0 := fun h0 ↦ hne (by rw [h0]; ring)
    have h₂ : Real.sin ((s - t) / 2) ≠ 0 := fun h0 ↦ hne (by rw [h0]; ring)
    rw [h, abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), logSinHalf, logSinHalf, ← sub_eq_add_neg]
    norm_num
    ring
  have hi : ∀ τ : ℝ, IntervalIntegrable (fun s ↦ logSinHalf (s + τ) * Real.cos (k * s))
      volume 0 (2 * π) := fun τ ↦ by
    have := (intervalIntegrable_logSinHalf (0 + τ) (2 * π + τ)).comp_add_right τ
    simp only [add_sub_cancel_right] at this
    exact this.mul_continuousOn (by fun_prop)
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hi t).add (hi (-t))), intervalIntegral.integral_add (hi t) (hi (-t)),
    intervalIntegral.integral_const_mul, integral_logSinHalf_shift, integral_logSinHalf_shift,
    mul_neg, Real.cos_neg]
  ring

private lemma integral_cos_one : ∫ s in (0 : ℝ)..2 * π, Real.cos s = 0 := by
  rw [integral_cos]; simp

private lemma integral_cos_mul {k : ℝ} (hk : k ≠ 0) (hs : Real.sin (k * (2 * π)) = 0) :
    ∫ s in (0 : ℝ)..2 * π, Real.cos (k * s) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun s ↦ Real.cos s) hk, integral_cos, hs]
  simp

/-- The cosine moments of orders `0`, `1` and `2` of `s ↦ log |cos s - b|`, for `|b| ≤ 1`. -/
private lemma integral_weight {b : ℝ} (hb : |b| ≤ 1) (p q r : ℝ) :
    ∫ s, (p + q * Real.cos (2 * s) + r * Real.cos s) * Real.log |Real.cos s - b| ∂angleLaw =
      -(p * Real.log 2) + q * (1 / 2 - b ^ 2) - r * b := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  set t := Real.arccos b
  have ht : Real.cos t = b := Real.cos_arccos hb₁ hb₂
  have h₀ := integral_log_cos_sub_mul_cos 0 t
  have h₁ := integral_log_cos_sub_mul_cos 1 t
  have h₂ := integral_log_cos_sub_mul_cos 2 t
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, Real.cos_zero,
    mul_one, integral_logSinHalf, integral_logSinHalf_mul_cos_one,
    integral_logSinHalf_mul_cos_two, integral_cos_one] at h₀ h₁ h₂
  rw [integral_cos_mul two_ne_zero (by
    rw [show 2 * (2 * π) = 2 * π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_two_pi])] at h₂
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h₀
  rw [Real.cos_two_mul] at h₂
  rw [ht] at h₀ h₁ h₂
  have hi := intervalIntegrable_log_cos_sub b 0 (2 * π)
  have he : ∀ s, (p + q * Real.cos (2 * s) + r * Real.cos s) * Real.log |Real.cos s - b| =
      p * Real.log |Real.cos s - b| + (q * (Real.log |Real.cos s - b| * Real.cos (2 * s)) +
        r * (Real.log |Real.cos s - b| * Real.cos s)) := fun s ↦ by ring
  rw [integral_angleLaw]
  simp only [he]
  rw [intervalIntegral.integral_add (hi.const_mul _)
      (((hi.mul_continuousOn (by fun_prop)).const_mul _).add
        ((hi.mul_continuousOn (by fun_prop)).const_mul _)),
    intervalIntegral.integral_add ((hi.mul_continuousOn (by fun_prop)).const_mul _)
      ((hi.mul_continuousOn (by fun_prop)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h₀, h₁, h₂]
  have := Real.pi_ne_zero
  field_simp
  ring

private lemma integral_trig_sq (α β γ : ℝ) :
    ∫ s, (α + β * Real.cos s + γ * Real.cos (2 * s)) ^ 2 ∂angleLaw =
      α ^ 2 + β ^ 2 / 2 + γ ^ 2 / 2 := by
  have he : ∀ s, (α + β * Real.cos s + γ * Real.cos (2 * s)) ^ 2 =
      (α ^ 2 + β ^ 2 / 2 + γ ^ 2 / 2) + ((2 * α * β + β * γ) * Real.cos s +
        ((2 * α * γ + β ^ 2 / 2) * Real.cos (2 * s) + (β * γ * Real.cos (3 * s) +
          γ ^ 2 / 2 * Real.cos (4 * s)))) := fun s ↦ by
    rw [show 4 * s = 2 * (2 * s) by ring, Real.cos_two_mul (2 * s), Real.cos_three_mul,
      Real.cos_two_mul]
    ring
  have hc : ∀ k c : ℝ, IntervalIntegrable (fun s ↦ c * Real.cos (k * s)) volume 0 (2 * π) :=
    fun k c ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hc₁ : ∀ c : ℝ, IntervalIntegrable (fun s ↦ c * Real.cos s) volume 0 (2 * π) :=
    fun c ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hz : ∀ n : ℕ, n ≠ 0 → ∫ s in (0 : ℝ)..2 * π, Real.cos (n * s) = 0 := fun n hn ↦
    integral_cos_mul (Nat.cast_ne_zero.2 hn) (by
      have := Real.sin_nat_mul_pi (n * 2)
      push_cast at this
      rwa [mul_assoc] at this)
  have h2 := hz 2 (by norm_num)
  have h3 := hz 3 (by norm_num)
  have h4 := hz 4 (by norm_num)
  push_cast at h2 h3 h4
  rw [integral_angleLaw]
  simp only [he]
  rw [intervalIntegral.integral_add (by simp)
      ((hc₁ _).add ((hc _ _).add ((hc _ _).add (hc _ _)))),
    intervalIntegral.integral_add (hc₁ _) ((hc _ _).add ((hc _ _).add (hc _ _))),
    intervalIntegral.integral_add (hc _ _) ((hc _ _).add (hc _ _)),
    intervalIntegral.integral_add (hc _ _) (hc _ _)]
  simp only [intervalIntegral.integral_const_mul, h2, h3, h4, integral_cos_one]
  have := Real.pi_ne_zero
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private lemma integral_add_three {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + (g x + h x)) ∂μ = ∫ x, f x ∂μ + (∫ x, g x ∂μ + ∫ x, h x ∂μ) := by
  have hgh : Integrable (fun x ↦ g x + h x) μ := hg.add hh
  rw [integral_add hf hgh, integral_add hg hh]

private lemma ae_pair_ne {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ t, |b t| ≤ 1) :
    ∀ᵐ z ∂angleLaw.prod angleLaw, Real.cos z.1 ≠ b z.2 := by
  have hs : MeasurableSet {q : ℝ × ℝ | Real.cos q.2 ≠ b q.1} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have h : ∀ᵐ q ∂angleLaw.prod angleLaw, Real.cos q.2 ≠ b q.1 :=
    (Measure.ae_prod_iff_ae_ae hs).2 (Filter.Eventually.of_forall fun t ↦ ae_cos_ne (hb₁ t))
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h

private lemma abs_log_le {x : ℝ} (hx : |x| ≤ 2) :
    |Real.log (|x|)| ≤ 2 * Real.log 2 - Real.log |x| := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h : Real.log |x| ≤ Real.log 2 := by
    rcases (abs_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact h2
    · exact Real.log_le_log h0 hx
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma abs_cos_sub_le {x b : ℝ} (hb : |b| ≤ 1) : |Real.cos x - b| ≤ 2 := by
  have := abs_sub (Real.cos x) b
  linarith [Real.abs_cos_le_one x]

private lemma integrable_log_pair {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ t, |b t| ≤ 1) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |Real.cos z.1 - b z.2|) (angleLaw.prod angleLaw) := by
  have hm : Measurable fun z : ℝ × ℝ ↦ Real.log |Real.cos z.1 - b z.2| :=
    Real.measurable_log.comp (by fun_prop)
  have hi : ∀ t, Integrable (fun s ↦ Real.log |Real.cos s - b t|) angleLaw := fun t ↦
    integrable_angleLaw (intervalIntegrable_log_cos_sub _ _ _)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hi, ?_⟩
  refine Integrable.of_bound hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (3 * Real.log 2) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h : ∫ s, ‖Real.log |Real.cos s - b t|‖ ∂angleLaw ≤
      ∫ s, (2 * Real.log 2 - Real.log |Real.cos s - b t|) ∂angleLaw :=
    integral_mono (hi t).norm ((integrable_const _).sub (hi t)) fun s ↦
      abs_log_le (abs_cos_sub_le (hb₁ t))
  have h₀ := integral_weight (hb₁ t) 1 0 0
  simp only [zero_mul, add_zero, one_mul, sub_zero] at h₀
  rw [integral_sub (integrable_const _) (hi t), h₀] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

private lemma integrable_weight_pair {b p : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ t, |b t| ≤ 1)
    (hp : Continuous p) {B : ℝ} (hB : ∀ t, |p t| ≤ B) (q r : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ (p z.2 + q * Real.cos (2 * z.1) + r * Real.cos z.1) *
      Real.log |Real.cos z.1 - b z.2|) (angleLaw.prod angleLaw) := by
  have hc : Continuous fun z : ℝ × ℝ ↦ p z.2 + q * Real.cos (2 * z.1) + r * Real.cos z.1 := by
    fun_prop
  refine (integrable_log_pair hb hb₁).bdd_mul (c := B + |q| + |r|) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have h₁ : |q * Real.cos (2 * z.1)| ≤ |q| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h₂ : |r * Real.cos z.1| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs]
  linarith [abs_add_le (p z.2 + q * Real.cos (2 * z.1)) (r * Real.cos z.1),
    abs_add_le (p z.2) (q * Real.cos (2 * z.1)), hB z.2]

private lemma integral_weight_pair {b p : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ t, |b t| ≤ 1)
    (hp : Continuous p) {B : ℝ} (hB : ∀ t, |p t| ≤ B) (q r : ℝ) :
    ∫ z, (p z.2 + q * Real.cos (2 * z.1) + r * Real.cos z.1) *
        Real.log |Real.cos z.1 - b z.2| ∂angleLaw.prod angleLaw =
      ∫ t, (-(p t * Real.log 2) + q * (1 / 2 - b t ^ 2) - r * b t) ∂angleLaw := by
  rw [integral_prod_symm _ (integrable_weight_pair hb hb₁ hp hB q r)]
  congr 1
  funext t
  exact integral_weight (hb₁ t) (p t) q r

private lemma integrable_half_log {G u : ℝ × ℝ → ℝ} (hG : Measurable G)
    (hu : Integrable (fun z ↦ Real.log |u z|) (angleLaw.prod angleLaw))
    (h₀ : ∀ᵐ z ∂angleLaw.prod angleLaw, u z ≠ 0) (h₁ : ∀ z, u z ^ 2 ≤ G z) (h₂ : ∀ z, G z ≤ 8) :
    Integrable (fun z ↦ 1 / 2 * Real.log (G z)) (angleLaw.prod angleLaw) := by
  refine (hu.abs.add (integrable_const 4)).mono'
    ((Real.measurable_log.comp hG).const_mul _).aestronglyMeasurable ?_
  filter_upwards [h₀] with z hz
  have hu2 : 0 < u z ^ 2 := by positivity
  have hG0 : 0 < G z := hu2.trans_le (h₁ z)
  have hlow : 2 * Real.log |u z| ≤ Real.log (G z) := by
    have := Real.log_le_log hu2 (h₁ z)
    rw [Real.log_pow] at this
    rw [Real.log_abs]
    exact_mod_cast this
  have hupp : Real.log (G z) ≤ 7 := by linarith [Real.log_le_sub_one_of_pos hG0, h₂ z]
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  constructor
  · linarith [neg_abs_le (Real.log |u z|)]
  · linarith [abs_nonneg (Real.log |u z|)]

private lemma add_sq_le {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) : u ^ 2 + v ^ 2 ≤ 8 := by
  nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v]

private lemma integrable_of_abs_le {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ t, |h t| ≤ C) :
    Integrable h angleLaw :=
  Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma abs_sub_le_two {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x - y| ≤ 2 := by
  linarith [abs_sub x y]

private lemma abs_sq_le_one {x : ℝ} (hx : |x| ≤ 1) : |x ^ 2| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx

/-- The energy integral of a lift of the arcsine law, bounded below through the variance of the
lift. -/
private lemma self_energy_ge {a : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ s, |a s| ≤ 1) :
    Integrable (fun z : ℝ × ℝ ↦ 1 / 2 * Real.log ((Real.cos z.1 - Real.cos z.2) ^ 2 +
        (a z.1 - a z.2) ^ 2)) (angleLaw.prod angleLaw) ∧
    -Real.log 2 + (∫ s, a s ^ 2 ∂angleLaw - (∫ s, a s ∂angleLaw) ^ 2) / 8 ≤
      ∫ z, 1 / 2 * Real.log ((Real.cos z.1 - Real.cos z.2) ^ 2 + (a z.1 - a z.2) ^ 2)
        ∂angleLaw.prod angleLaw := by
  have hcos := integrable_log_pair Real.measurable_cos Real.abs_cos_le_one
  have hne := ae_pair_ne Real.measurable_cos Real.abs_cos_le_one
  have hint : Integrable (fun z : ℝ × ℝ ↦ 1 / 2 * Real.log ((Real.cos z.1 - Real.cos z.2) ^ 2 +
      (a z.1 - a z.2) ^ 2)) (angleLaw.prod angleLaw) :=
    integrable_half_log (by fun_prop) hcos (hne.mono fun z hz ↦ sub_ne_zero.2 hz)
      (fun z ↦ le_add_of_nonneg_right (sq_nonneg _))
      fun z ↦ add_sq_le (abs_cos_sub_le (Real.abs_cos_le_one _)) (abs_sub_le_two (ha₁ _) (ha₁ _))
  refine ⟨hint, ?_⟩
  have ha2 : Integrable (fun s ↦ a s ^ 2) angleLaw :=
    integrable_of_abs_le (by fun_prop) fun s ↦ abs_sq_le_one (ha₁ s)
  have ha0 : Integrable a angleLaw := integrable_of_abs_le ha ha₁
  have h1 : Integrable (fun z : ℝ × ℝ ↦ a z.1 ^ 2) (angleLaw.prod angleLaw) := ha2.comp_fst _
  have h2 : Integrable (fun z : ℝ × ℝ ↦ a z.2 ^ 2) (angleLaw.prod angleLaw) := ha2.comp_snd _
  have h3 : Integrable (fun z : ℝ × ℝ ↦ a z.1 * a z.2) (angleLaw.prod angleLaw) :=
    ha0.mul_prod ha0
  have hsq : ∫ z, (a z.1 - a z.2) ^ 2 / 16 ∂angleLaw.prod angleLaw =
      (∫ s, a s ^ 2 ∂angleLaw - (∫ s, a s ∂angleLaw) ^ 2) / 8 := by
    have he : ∀ z : ℝ × ℝ, (a z.1 - a z.2) ^ 2 / 16 =
        1 / 16 * a z.1 ^ 2 + (1 / 16 * a z.2 ^ 2 + -(1 / 8) * (a z.1 * a z.2)) := fun z ↦ by ring
    simp only [he]
    rw [integral_add_three (h1.const_mul _) (h2.const_mul _) (h3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun s ↦ a s ^ 2), integral_fun_snd (fun s ↦ a s ^ 2),
      integral_prod_mul]
    simp only [probReal_univ, one_smul]
    ring
  have hlog : ∫ z, Real.log |Real.cos z.1 - Real.cos z.2| ∂angleLaw.prod angleLaw =
      -Real.log 2 := by
    have h := integral_weight_pair Real.measurable_cos Real.abs_cos_le_one
      (p := fun _ ↦ 1) continuous_const (B := 1) (by simp) 0 0
    simpa using h
  have hsqi : Integrable (fun z : ℝ × ℝ ↦ (a z.1 - a z.2) ^ 2 / 16) (angleLaw.prod angleLaw) :=
    (((h1.add h2).sub (h3.const_mul 2)).div_const 16).congr
      (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  rw [← hsq, ← hlog, ← integral_add hcos hsqi]
  refine integral_mono_ae (hcos.add hsqi) hint ?_
  filter_upwards [hne] with z hz
  exact half_log_add_sq_ge (sub_ne_zero.2 hz) (abs_cos_sub_le (Real.abs_cos_le_one _))
    (abs_sub_le_two (ha₁ _) (ha₁ _))

private lemma integrable_const_mul_cos (c x : ℝ) :
    Integrable (fun t ↦ c * Real.cos (x * t)) angleLaw :=
  integrable_angleLaw (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The mean square of a trigonometric polynomial in two independent uniform angles. -/
private lemma integral_trig_sq_pair (α β γ δ : ℝ) :
    ∫ z : ℝ × ℝ, (α * Real.cos (2 * z.2) + β * Real.cos z.2 + γ * Real.cos z.1 +
        δ * Real.cos (2 * z.1)) ^ 2 ∂angleLaw.prod angleLaw =
      (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) / 2 := by
  have hi : Integrable (fun z : ℝ × ℝ ↦ (α * Real.cos (2 * z.2) + β * Real.cos z.2 +
      γ * Real.cos z.1 + δ * Real.cos (2 * z.1)) ^ 2) (angleLaw.prod angleLaw) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      ((|α| + |β| + |γ| + |δ|) ^ 2) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have h : ∀ c x : ℝ, |c * Real.cos x| ≤ |c| := fun c x ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h _ _) (h _ _))) (h _ _))) (h _ _))
  rw [integral_prod_symm _ hi]
  have h₁ : ∀ t, ∫ s, (α * Real.cos (2 * t) + β * Real.cos t + γ * Real.cos s +
      δ * Real.cos (2 * s)) ^ 2 ∂angleLaw =
        (0 + β * Real.cos t + α * Real.cos (2 * t)) ^ 2 + (γ ^ 2 / 2 + δ ^ 2 / 2) := fun t ↦ by
    rw [integral_trig_sq]; ring
  have h₂ : Integrable (fun t ↦ (0 + β * Real.cos t + α * Real.cos (2 * t)) ^ 2) angleLaw :=
    integrable_angleLaw (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [h₁]
  rw [integral_add h₂ (integrable_const _), integral_trig_sq]
  simp only [integral_const, probReal_univ, one_smul]
  ring

private lemma integral_cos_angleLaw : ∫ t, Real.cos t ∂angleLaw = 0 := by
  rw [integral_angleLaw, integral_cos_one, mul_zero]

private lemma integral_cos_two_angleLaw : ∫ t, Real.cos (2 * t) ∂angleLaw = 0 := by
  rw [integral_angleLaw, integral_cos_mul two_ne_zero (by
    rw [show 2 * (2 * π) = 2 * π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_two_pi]),
    mul_zero]

/-- The constant term and the terms in one of the two angles of the weights `1 + k` and `1 - k` of
`cross_energy_ge`. -/
private noncomputable def sideWeight (m t : ℝ) : ℝ :=
  1 + (-(1 / 8) * Real.cos (2 * t) + m / 4 * Real.cos t)

private lemma continuous_sideWeight (m : ℝ) : Continuous (sideWeight m) := by
  unfold sideWeight
  fun_prop

private lemma abs_mul_cos_le {m : ℝ} (hm : |m| ≤ 1) (x : ℝ) : |m / 4 * Real.cos x| ≤ 1 / 4 := by
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [Real.abs_cos_le_one x, abs_nonneg m, abs_nonneg (Real.cos x)]

private lemma abs_eighth_mul_cos_le (x : ℝ) : |1 / 8 * Real.cos (2 * x)| ≤ 1 / 8 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  nlinarith [Real.abs_cos_le_one (2 * x)]

private lemma abs_sideWeight_le {m : ℝ} (hm : |m| ≤ 1) (t : ℝ) : |sideWeight m t| ≤ 2 := by
  have h₁ := abs_le.1 (abs_mul_cos_le hm t)
  have h₂ := abs_le.1 (abs_eighth_mul_cos_le t)
  exact abs_le.2 ⟨by unfold sideWeight; linarith, by unfold sideWeight; linarith⟩

private lemma integral_sideWeight (m : ℝ) : ∫ t, sideWeight m t ∂angleLaw = 1 := by
  have h : Integrable (fun t ↦ m / 4 * Real.cos t) angleLaw :=
    integrable_angleLaw (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [sideWeight]
  rw [integral_add_three (integrable_const _) (integrable_const_mul_cos _ _) h,
    integral_const_mul, integral_const_mul, integral_cos_angleLaw, integral_cos_two_angleLaw]
  simp

private lemma integral_side {h : ℝ → ℝ} (hh : Measurable h) (hh₁ : ∀ t, |h t| ≤ 1) (m m' : ℝ) :
    ∫ z, (sideWeight m z.2 + 1 / 8 * Real.cos (2 * z.1) + -(m' / 4) * Real.cos z.1) *
        Real.log |Real.cos z.1 - h z.2| ∂angleLaw.prod angleLaw =
      -Real.log 2 + 1 / 16 - (∫ t, h t ^ 2 ∂angleLaw) / 8 + m' / 4 * ∫ t, h t ∂angleLaw := by
  have hw := continuous_sideWeight m
  have hB : ∀ t, |sideWeight m t| ≤ 2 + |m| := fun t ↦ by
    have h₁ : |m / 4 * Real.cos t| ≤ |m| := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [Real.abs_cos_le_one t, abs_nonneg m, abs_nonneg (Real.cos t)]
    have h₂ := abs_le.1 h₁
    have h₃ := abs_le.1 (abs_eighth_mul_cos_le t)
    have := abs_nonneg m
    exact abs_le.2 ⟨by unfold sideWeight; linarith, by unfold sideWeight; linarith⟩
  rw [integral_weight_pair hh hh₁ hw hB]
  have hi : Integrable h angleLaw := integrable_of_abs_le hh hh₁
  have hi₂ : Integrable (fun t ↦ h t ^ 2) angleLaw :=
    integrable_of_abs_le (by fun_prop) fun s ↦ abs_sq_le_one (hh₁ s)
  have hwi : Integrable (sideWeight m) angleLaw := integrable_of_abs_le hw.measurable hB
  have he : ∀ t, -(sideWeight m t * Real.log 2) + 1 / 8 * (1 / 2 - h t ^ 2) - -(m' / 4) * h t =
      1 / 16 + ((-Real.log 2) * sideWeight m t + (-(1 / 8) * h t ^ 2 + m' / 4 * h t)) :=
    fun t ↦ by ring
  have h₁ : Integrable (fun t ↦ -(1 / 8) * h t ^ 2 + m' / 4 * h t) angleLaw :=
    (hi₂.const_mul _).add (hi.const_mul _)
  simp only [he]
  rw [integral_add_three (integrable_const _) (hwi.const_mul _) h₁,
    integral_add (hi₂.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sideWeight]
  simp only [integral_const, probReal_univ, one_smul]
  ring

private lemma abs_integral_le_one {h : ℝ → ℝ} (hh : ∀ s, |h s| ≤ 1) :
    |∫ s, h s ∂angleLaw| ≤ 1 := by
  have h' := norm_integral_le_of_norm_le_const (μ := angleLaw) (f := h) (C := 1)
    (Filter.Eventually.of_forall hh)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h'

/-- The integrated form of `log_add_sq_ge`, with the weight `k` kept abstract. -/
private lemma integral_log_add_sq_ge {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {u v k : ℝ × ℝ → ℝ} (hu : ∀ᵐ z ∂P, u z ≠ 0) (hv : ∀ᵐ z ∂P, v z ≠ 0) (hk : ∀ z, |k z| < 1)
    (hU : Integrable (fun z ↦ (1 + k z) * Real.log |u z|) P)
    (hV : Integrable (fun z ↦ (1 - k z) * Real.log |v z|) P)
    (hK : Integrable (fun z ↦ k z ^ 2) P)
    (hint : Integrable (fun z ↦ 1 / 2 * Real.log (u z ^ 2 + v z ^ 2)) P) :
    ∫ z, (1 + k z) * Real.log |u z| ∂P + ∫ z, (1 - k z) * Real.log |v z| ∂P + Real.log 2 -
        ∫ z, k z ^ 2 ∂P ≤ 2 * ∫ z, 1 / 2 * Real.log (u z ^ 2 + v z ^ 2) ∂P := by
  have h₁ : Integrable (fun z ↦ (1 + k z) * Real.log |u z| + (1 - k z) * Real.log |v z|) P :=
    hU.add hV
  have h₂ : Integrable (fun z ↦ (1 + k z) * Real.log |u z| + (1 - k z) * Real.log |v z| +
    Real.log 2) P := h₁.add (integrable_const _)
  have h₃ : ∫ z, ((1 + k z) * Real.log |u z| + (1 - k z) * Real.log |v z| + Real.log 2 -
      k z ^ 2) ∂P = ∫ z, (1 + k z) * Real.log |u z| ∂P + ∫ z, (1 - k z) * Real.log |v z| ∂P +
        Real.log 2 - ∫ z, k z ^ 2 ∂P := by
    rw [integral_sub h₂ hK, integral_add h₁ (integrable_const _), integral_add hU hV]
    simp only [integral_const, probReal_univ, one_smul]
  rw [← h₃, ← integral_const_mul]
  refine integral_mono_ae (h₂.sub hK) (hint.const_mul 2) ?_
  filter_upwards [hu, hv] with z hz₁ hz₂
  have := log_add_sq_ge hz₁ hz₂ (hk z)
  linarith

/-- The mutual energy integral of two transversal lifts of the arcsine law. -/
private lemma cross_energy_ge {a b : ℝ → ℝ} (ha : Measurable a) (ha₁ : ∀ s, |a s| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ s, |b s| ≤ 1) :
    Integrable (fun z : ℝ × ℝ ↦ 1 / 2 * Real.log ((Real.cos z.1 - b z.2) ^ 2 +
        (Real.cos z.2 - a z.1) ^ 2)) (angleLaw.prod angleLaw) ∧
    -Real.log 2 + 7 / 64 - (∫ s, a s ^ 2 ∂angleLaw + ∫ s, b s ^ 2 ∂angleLaw) / 8 +
        ((∫ s, a s ∂angleLaw) ^ 2 + (∫ s, b s ∂angleLaw) ^ 2) * (7 / 32) ≤
      2 * ∫ z, 1 / 2 * Real.log ((Real.cos z.1 - b z.2) ^ 2 + (Real.cos z.2 - a z.1) ^ 2)
        ∂angleLaw.prod angleLaw := by
  have hune : ∀ᵐ z ∂angleLaw.prod angleLaw, Real.cos z.1 - b z.2 ≠ 0 :=
    (ae_pair_ne hb hb₁).mono fun z hz ↦ sub_ne_zero.2 hz
  have hvne : ∀ᵐ z ∂angleLaw.prod angleLaw, Real.cos z.2 - a z.1 ≠ 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((ae_pair_ne ha ha₁).mono fun z hz ↦ sub_ne_zero.2 hz)
  have hint : Integrable (fun z : ℝ × ℝ ↦ 1 / 2 * Real.log ((Real.cos z.1 - b z.2) ^ 2 +
      (Real.cos z.2 - a z.1) ^ 2)) (angleLaw.prod angleLaw) :=
    integrable_half_log (by fun_prop) (integrable_log_pair hb hb₁) hune
      (fun z ↦ le_add_of_nonneg_right (sq_nonneg _))
      fun z ↦ add_sq_le (abs_cos_sub_le (hb₁ _)) (abs_cos_sub_le (ha₁ _))
  refine ⟨hint, ?_⟩
  have hma₁ := abs_integral_le_one ha₁
  have hmb₁ := abs_integral_le_one hb₁
  have hUv := integral_side hb hb₁ (∫ s, a s ∂angleLaw) (∫ s, b s ∂angleLaw)
  have hVv := integral_side ha ha₁ (∫ s, b s ∂angleLaw) (∫ s, a s ∂angleLaw)
  generalize (∫ s, a s ∂angleLaw) = ma at *
  generalize (∫ s, b s ∂angleLaw) = mb at *
  have hU := integrable_weight_pair hb hb₁ (continuous_sideWeight ma) (abs_sideWeight_le hma₁)
    (1 / 8) (-(mb / 4))
  have hV := (integrable_weight_pair ha ha₁ (continuous_sideWeight mb) (abs_sideWeight_le hmb₁)
    (1 / 8) (-(ma / 4))).swap
  rw [← integral_prod_swap] at hVv
  -- The weights in the arithmetic-geometric mean inequality are `(1 ± k) / 2`.
  let k : ℝ × ℝ → ℝ := fun z ↦ -(1 / 8) * Real.cos (2 * z.2) + ma / 4 * Real.cos z.2 +
    -(mb / 4) * Real.cos z.1 + 1 / 8 * Real.cos (2 * z.1)
  have hk₁ : ∀ z, |k z| ≤ 3 / 4 := fun z ↦ by
    have h₁ := abs_le.1 (abs_mul_cos_le hma₁ z.2)
    have h₂ := abs_le.1 (abs_eighth_mul_cos_le z.2)
    have h₃ := abs_le.1 (abs_mul_cos_le hmb₁ z.1)
    have h₄ := abs_le.1 (abs_eighth_mul_cos_le z.1)
    exact abs_le.2 ⟨by dsimp only [k]; linarith, by dsimp only [k]; linarith⟩
  have hki : Integrable (fun z ↦ k z ^ 2) (angleLaw.prod angleLaw) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun z ↦ abs_sq_le_one ((hk₁ z).trans (by norm_num)))
  have hkv : ∫ z, k z ^ 2 ∂angleLaw.prod angleLaw =
      ((-(1 / 8)) ^ 2 + (ma / 4) ^ 2 + (-(mb / 4)) ^ 2 + (1 / 8) ^ 2) / 2 :=
    integral_trig_sq_pair _ _ _ _
  have e₁ : ∀ z : ℝ × ℝ, sideWeight ma z.2 + 1 / 8 * Real.cos (2 * z.1) +
      -(mb / 4) * Real.cos z.1 = 1 + k z := fun z ↦ by simp only [sideWeight, k]; ring
  have e₂ : ∀ z : ℝ × ℝ, sideWeight mb z.1 + 1 / 8 * Real.cos (2 * z.2) +
      -(ma / 4) * Real.cos z.2 = 1 - k z := fun z ↦ by simp only [sideWeight, k]; ring
  have hV' : Integrable (fun z : ℝ × ℝ ↦ (1 - k z) * Real.log |Real.cos z.2 - a z.1|)
      (angleLaw.prod angleLaw) :=
    hV.congr (Filter.Eventually.of_forall fun z ↦ by
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, e₂])
  simp only [e₁] at hU hUv
  simp only [Prod.fst_swap, Prod.snd_swap, e₂] at hVv
  have h := integral_log_add_sq_ge hune hvne (fun z ↦ (hk₁ z).trans_lt (by norm_num)) hU hV'
    hki hint
  rw [hUv, hVv, hkv] at h
  refine le_trans (le_of_eq ?_) h
  ring

/-- A compact set of reals of length at least `L` has a `1`-Lipschitz image covering `[0, L]`. -/
private lemma exists_contraction {F : Set ℝ} (hF : IsCompact F) {L : ℝ} (hL : 0 < L)
    (hvol : ENNReal.ofReal L ≤ volume F) :
    ∃ T : ℝ → ℝ, (∀ x y, |T x - T y| ≤ |x - y|) ∧ (∀ x, T x ∈ Icc 0 L) ∧
      ∀ c ∈ Icc 0 L, ∃ x ∈ F, T x = c := by
  have hfin : ∀ S : Set ℝ, volume (F ∩ S) ≠ ⊤ := fun S ↦
    ((measure_mono inter_subset_left).trans_lt hF.measure_lt_top).ne
  let g : ℝ → ℝ := fun x ↦ volume.real (F ∩ Iic x)
  have hmono : Monotone g := fun x y hxy ↦
    measureReal_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hxy)) (hfin _)
  have hstep : ∀ x y, x ≤ y → g y - g x ≤ y - x := by
    intro x y hxy
    have hsub : F ∩ Iic y ⊆ (F ∩ Iic x) ∪ Ioc x y := fun z hz ↦ by
      by_cases h : z ≤ x
      · exact Or.inl ⟨hz.1, h⟩
      · exact Or.inr ⟨not_le.1 h, hz.2⟩
    have h₁ : g y ≤ volume.real ((F ∩ Iic x) ∪ Ioc x y) :=
      measureReal_mono hsub ((measure_union_lt_top (hfin _).lt_top (by simp)).ne)
    have h₂ := measureReal_union_le (μ := volume) (F ∩ Iic x) (Ioc x y)
    rw [Real.volume_real_Ioc_of_le hxy] at h₂
    linarith
  have hlip : ∀ x y, |g x - g y| ≤ |x - y| := by
    intro x y
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono h)), abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.2 h)]
      exact hstep x y h
    · rw [abs_of_nonneg (sub_nonneg.2 (hmono h)), abs_of_nonneg (sub_nonneg.2 h)]
      exact hstep y x h
  have hgc : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [Real.dist_eq] using hlip x y).continuous
  have hne : F.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp [hL.not_ge] at hvol
  obtain ⟨m, hmF, hm⟩ := hF.exists_isLeast hne
  obtain ⟨M, hMF, hM⟩ := hF.exists_isGreatest hne
  have hgm : g m = 0 := by
    have : F ∩ Iic m ⊆ {m} := fun z hz ↦ le_antisymm hz.2 (hm hz.1)
    have h0 : volume (F ∩ Iic m) = 0 := measure_mono_null this (by simp)
    simp [g, Measure.real, h0]
  have hgM : L ≤ g M := by
    have : F ∩ Iic M = F := inter_eq_left.2 fun z hz ↦ hM hz
    simp only [g, this]
    exact (ENNReal.ofReal_le_iff_le_toReal hF.measure_lt_top.ne).1 hvol
  refine ⟨fun x ↦ min (g x) L, fun x y ↦ ?_, fun x ↦ ⟨le_min measureReal_nonneg hL.le,
    min_le_right _ _⟩, fun c hc ↦ ?_⟩
  · exact (abs_min_sub_min_le_max (g x) L (g y) L).trans (by simpa using hlip x y)
  · rcases hc.1.eq_or_lt with rfl | hc0
    · exact ⟨m, hmF, by simp [hgm, hL.le]⟩
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (hm hMF) hgc.continuousOn
      (show c ∈ Icc (g m) (g M) from ⟨hgm ▸ hc.1, hc.2.trans hgM⟩)
    have hK : IsCompact (F ∩ Iic y) := hF.inter_right isClosed_Iic
    have hKne : (F ∩ Iic y).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h0
      simp only [g, h0, measureReal_empty] at hy
      exact hc0.ne hy
    obtain ⟨x, hx, hxmax⟩ := hK.exists_isGreatest hKne
    refine ⟨x, hx.1, ?_⟩
    have : F ∩ Iic x = F ∩ Iic y := Subset.antisymm
      (inter_subset_inter_right _ (Iic_subset_Iic.2 hx.2)) fun z hz ↦ ⟨hz.1, hxmax hz⟩
    simp only [g] at hy ⊢
    rw [this, hy, min_eq_left hc.2]

/-- A compact planar set whose first projection contains the range of a continuous function
has a measurable section above that function. -/
private lemma exists_section {K : Set (ℝ × ℝ)} (hK : IsCompact K) {g : ℝ → ℝ}
    (hg : Continuous g) (h : ∀ s, ∃ y, (g s, y) ∈ K) :
    ∃ a : ℝ → ℝ, Measurable a ∧ ∀ s, (g s, a s) ∈ K := by
  let S : ℝ → Set ℝ := fun s ↦ {y | (g s, y) ∈ K}
  have hS : ∀ s, IsCompact (S s) := fun s ↦ by
    have : S s = Prod.snd '' (K ∩ {p | p.1 = g s}) := by
      ext y
      constructor
      · exact fun hy ↦ ⟨(g s, y), ⟨hy, rfl⟩, rfl⟩
      · rintro ⟨⟨x, z⟩, ⟨hz, hx⟩, rfl⟩
        have hx' : x = g s := hx
        subst hx'
        exact hz
    rw [this]
    exact (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have hmem : ∀ s, sSup (S s) ∈ S s := fun s ↦ (hS s).sSup_mem (h s)
  refine ⟨fun s ↦ sSup (S s), measurable_of_Ici fun c ↦ ?_, hmem⟩
  have hpre : (fun s ↦ sSup (S s)) ⁻¹' Ici c = g ⁻¹' (Prod.fst '' (K ∩ {p | c ≤ p.2})) := by
    ext s
    constructor
    · exact fun hs ↦ ⟨(g s, sSup (S s)), ⟨hmem s, hs⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hy, hcy⟩, hx⟩
      have hx' : x = g s := hx
      subst hx'
      exact le_trans hcy (le_csSup (hS s).bddAbove hy)
  rw [hpre]
  exact (((hK.inter_right (isClosed_le continuous_const continuous_snd)).image
    continuous_fst).isClosed.preimage hg).measurableSet

/-- For a unit vector `u` (`‖u‖ = 1`), `projectionLength f u` is at most the measure of the
image of `levelSet f` under `⟪u, ·⟫`. -/
private lemma projectionLength_le (f : ℂ[X]) {u : ℂ} (hu : ‖u‖ = 1) :
    projectionLength f u ≤ volume ((fun z : ℂ ↦ inner ℝ u z) '' levelSet f) := by
  let e : ℝ → (ℝ ∙ u) := fun t ↦ t • ⟨u, Submodule.mem_span_singleton_self u⟩
  have he : LipschitzWith 1 e := LipschitzWith.of_dist_le_mul fun s t ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← Submodule.norm_coe, hu, Real.dist_eq]
    simp
  have himage : (ℝ ∙ u).orthogonalProjectionOnto '' levelSet f =
      e '' ((fun z : ℂ ↦ inner ℝ u z) '' levelSet f) := by
    rw [image_image]
    refine image_congr fun z _ ↦ Subtype.ext ?_
    exact Submodule.starProjection_unit_singleton ℝ hu z
  rw [projectionLength, himage]
  refine (he.hausdorffMeasure_image_le zero_le_one _).trans ?_
  rw [hausdorffMeasure_real]
  simp

private lemma isCompact_levelSet {f : ℂ[X]} (hf : 0 < f.degree) : IsCompact (levelSet f) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by fun_prop) continuous_const) ?_
  have h := f.tendsto_norm_atTop hf (tendsto_norm_cobounded_atTop (E := ℂ))
  have h₂ := h.eventually (Filter.eventually_gt_atTop 1)
  exact Bornology.isBounded_def.2 (Filter.mem_of_superset h₂ fun x hx h' ↦
    not_le.2 (show 1 < ‖eval x f‖ from hx) h')

/-- A compact subset of the square `[-1, 1] × [-1, 1]` that projects onto `[-1, 1]` along both axes
carries a probability measure for which the integral of `log |z - w|` is at least
`(7 / 64 - 3 * log 2) / 4`. -/
private lemma exists_measure_energy_ge {K : Set ℂ} (hK : IsCompact K)
    (hre : ∀ z ∈ K, |z.re| ≤ 1) (him : ∀ z ∈ K, |z.im| ≤ 1)
    (hx : ∀ x : ℝ, |x| ≤ 1 → ∃ z ∈ K, z.re = x) (hy : ∀ y : ℝ, |y| ≤ 1 → ∃ z ∈ K, z.im = y) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ K) ∧
      Integrable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖) (μ.prod μ) ∧
      (∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) ∧
      (-(3 * Real.log 2) + 7 / 64) / 4 ≤ ∫ p, Real.log ‖p.1 - p.2‖ ∂μ.prod μ := by
  obtain ⟨a, ha, haK⟩ := exists_section (K := (fun z : ℂ ↦ (z.re, z.im)) '' K)
    (hK.image (by fun_prop)) Real.continuous_cos fun s ↦ by
      obtain ⟨z, hz, hzs⟩ := hx _ (Real.abs_cos_le_one s)
      exact ⟨z.im, z, hz, by simp only [hzs]⟩
  obtain ⟨b, hb, hbK⟩ := exists_section (K := (fun z : ℂ ↦ (z.im, z.re)) '' K)
    (hK.image (by fun_prop)) Real.continuous_cos fun s ↦ by
      obtain ⟨z, hz, hzs⟩ := hy _ (Real.abs_cos_le_one s)
      exact ⟨z.re, z, hz, by simp only [hzs]⟩
  let A : ℝ → ℂ := fun s ↦ ⟨Real.cos s, a s⟩
  let B : ℝ → ℂ := fun t ↦ ⟨b t, Real.cos t⟩
  have hAK : ∀ s, A s ∈ K := fun s ↦ by
    obtain ⟨z, hz, hzs⟩ := haK s
    have : z = A s := Complex.ext (congrArg Prod.fst hzs) (congrArg Prod.snd hzs)
    rwa [← this]
  have hBK : ∀ s, B s ∈ K := fun s ↦ by
    obtain ⟨z, hz, hzs⟩ := hbK s
    have : z = B s := Complex.ext (congrArg Prod.snd hzs) (congrArg Prod.fst hzs)
    rwa [← this]
  have ha₁ : ∀ s, |a s| ≤ 1 := fun s ↦ him _ (hAK s)
  have hb₁ : ∀ s, |b s| ≤ 1 := fun s ↦ hre _ (hBK s)
  have hAm : Measurable A := Complex.measurableEquivRealProd.symm.measurable.comp
    (Real.measurable_cos.prodMk ha)
  have hBm : Measurable B := Complex.measurableEquivRealProd.symm.measurable.comp
    (hb.prodMk Real.measurable_cos)
  have hlog : ∀ z : ℂ, Real.log ‖z‖ = 1 / 2 * Real.log (z.re ^ 2 + z.im ^ 2) := fun z ↦ by
    have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h, Real.log_pow]
    push_cast
    ring
  let F : ℂ × ℂ → ℝ := fun p ↦ Real.log ‖p.1 - p.2‖
  have hFm : Measurable F := Real.measurable_log.comp (by fun_prop)
  let μA := angleLaw.map A
  let μB := angleLaw.map B
  have : IsProbabilityMeasure μA :=
    (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μB :=
    (Measure.isProbabilityMeasure_map_iff hBm.aemeasurable).2 inferInstance
  have hprod : ∀ {S T : ℝ → ℂ}, Measurable S → Measurable T →
      (angleLaw.map S).prod (angleLaw.map T) =
        (angleLaw.prod angleLaw).map (Prod.map S T) := fun hS hT ↦
    Measure.map_prod_map _ _ hS hT
  have hintmap : ∀ {S T : ℝ → ℂ}, Measurable S → Measurable T →
      Integrable (fun z : ℝ × ℝ ↦ F (S z.1, T z.2)) (angleLaw.prod angleLaw) →
      Integrable F ((angleLaw.map S).prod (angleLaw.map T)) ∧
        ∫ p, F p ∂(angleLaw.map S).prod (angleLaw.map T) =
          ∫ z, F (S z.1, T z.2) ∂angleLaw.prod angleLaw := fun hS hT h ↦ by
    rw [hprod hS hT]
    exact ⟨(integrable_map_measure hFm.aestronglyMeasurable (hS.prodMap hT).aemeasurable).2 h,
      integral_map (hS.prodMap hT).aemeasurable hFm.aestronglyMeasurable⟩
  have hnemap : ∀ {S T : ℝ → ℂ}, Measurable S → Measurable T →
      (∀ᵐ z ∂angleLaw.prod angleLaw, S z.1 ≠ T z.2) →
      ∀ᵐ p ∂(angleLaw.map S).prod (angleLaw.map T), p.1 ≠ p.2 := fun hS hT h ↦ by
    rw [hprod hS hT]
    exact (ae_map_iff (p := fun p : ℂ × ℂ ↦ p.1 ≠ p.2) (hS.prodMap hT).aemeasurable
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 h
  obtain ⟨hiA, hvA⟩ := self_energy_ge ha ha₁
  obtain ⟨hiB, hvB⟩ := self_energy_ge hb hb₁
  obtain ⟨hiC, hvC⟩ := cross_energy_ge ha ha₁ hb hb₁
  have eA : ∀ z : ℝ × ℝ, F (A z.1, A z.2) =
      1 / 2 * Real.log ((Real.cos z.1 - Real.cos z.2) ^ 2 + (a z.1 - a z.2) ^ 2) := fun z ↦
    hlog _
  have eB : ∀ z : ℝ × ℝ, F (B z.1, B z.2) =
      1 / 2 * Real.log ((Real.cos z.1 - Real.cos z.2) ^ 2 + (b z.1 - b z.2) ^ 2) := fun z ↦ by
    rw [add_comm]; exact hlog _
  have eC : ∀ z : ℝ × ℝ, F (A z.1, B z.2) =
      1 / 2 * Real.log ((Real.cos z.1 - b z.2) ^ 2 + (Real.cos z.2 - a z.1) ^ 2) := fun z ↦ by
    rw [← neg_sub (a z.1), neg_sq]; exact hlog _
  simp only [← eA] at hiA hvA
  simp only [← eB] at hiB hvB
  simp only [← eC] at hiC hvC
  have hsymm : ∀ p : ℂ × ℂ, F p.swap = F p := fun p ↦ by
    simp only [F, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
  have hiC' : Integrable (fun z : ℝ × ℝ ↦ F (B z.1, A z.2)) (angleLaw.prod angleLaw) :=
    hiC.swap.congr (Filter.Eventually.of_forall fun z ↦ hsymm (B z.1, A z.2))
  have hvC' : ∫ z, F (B z.1, A z.2) ∂angleLaw.prod angleLaw =
      ∫ z, F (A z.1, B z.2) ∂angleLaw.prod angleLaw := by
    rw [← integral_prod_swap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ hsymm (A z.1, B z.2))
  obtain ⟨jA, wA⟩ := hintmap hAm hAm hiA
  obtain ⟨jB, wB⟩ := hintmap hBm hBm hiB
  obtain ⟨jC, wC⟩ := hintmap hAm hBm hiC
  obtain ⟨jC', wC'⟩ := hintmap hBm hAm hiC'
  have nA := hnemap hAm hAm ((ae_pair_ne Real.measurable_cos Real.abs_cos_le_one).mono
    fun z hz h ↦ hz (show (A z.1).re = (A z.2).re from congrArg Complex.re h))
  have nB := hnemap hBm hBm ((ae_pair_ne Real.measurable_cos Real.abs_cos_le_one).mono
    fun z hz h ↦ hz (show (B z.1).im = (B z.2).im from congrArg Complex.im h))
  have nC := hnemap hAm hBm ((ae_pair_ne hb hb₁).mono
    fun z hz h ↦ hz (show (A z.1).re = (B z.2).re from congrArg Complex.re h))
  have nC' := hnemap hBm hAm ((ae_pair_ne ha ha₁).mono
    fun z hz h ↦ hz (show (B z.1).im = (A z.2).im from congrArg Complex.im h))
  let c : ℝ≥0∞ := 2⁻¹
  have hc : c ≠ ⊤ := by simp [c]
  have hμ : (c • (μA + μB)).prod (c • (μA + μB)) =
      c • c • ((μA.prod μA + μA.prod μB) + (μB.prod μA + μB.prod μB)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.add_prod, Measure.prod_add,
      Measure.prod_add]
  refine ⟨c • (μA + μB), ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [smul_apply, add_apply, measure_univ, measure_univ, one_add_one_eq_two, smul_eq_mul]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  · refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
    · exact (ae_map_iff hAm.aemeasurable hK.isClosed.measurableSet).2
        (Filter.Eventually.of_forall hAK)
    · exact (ae_map_iff hBm.aemeasurable hK.isClosed.measurableSet).2
        (Filter.Eventually.of_forall hBK)
  · rw [hμ]
    exact (((jA.add_measure jC).add_measure (jC'.add_measure jB)).smul_measure hc).smul_measure hc
  · rw [hμ]
    exact Measure.ae_smul_measure (Measure.ae_smul_measure (ae_add_measure_iff.2
      ⟨ae_add_measure_iff.2 ⟨nA, nC⟩, ae_add_measure_iff.2 ⟨nC', nB⟩⟩) _) _
  · rw [hμ, integral_smul_measure, integral_smul_measure,
      integral_add_measure (jA.add_measure jC) (jC'.add_measure jB),
      integral_add_measure jA jC, integral_add_measure jC' jB, wA, wB, wC, wC', hvC']
    have hc2 : c.toReal = 1 / 2 := by simp [c]
    rw [hc2, smul_eq_mul, smul_eq_mul]
    nlinarith [sq_nonneg (∫ s, a s ∂angleLaw), sq_nonneg (∫ s, b s ∂angleLaw)]

/-- The two coordinate projections of the sublevel set of a monic polynomial of positive degree do
not both have length at least `3.3`. -/
private lemma not_both_long {f : ℂ[X]} (hf : f.Monic) (hdeg : 0 < f.degree)
    (h₁ : ENNReal.ofReal (33 / 10) ≤ volume (Complex.re '' levelSet f))
    (h₂ : ENNReal.ofReal (33 / 10) ≤ volume (Complex.im '' levelSet f)) : False := by
  have hE := isCompact_levelSet hdeg
  obtain ⟨T, hT, hTm, hTs⟩ := exists_contraction (hE.image Complex.continuous_re)
    (by norm_num) h₁
  obtain ⟨U, hU, hUm, hUs⟩ := exists_contraction (hE.image Complex.continuous_im)
    (by norm_num) h₂
  have hTc : Continuous T := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq] using hT x y).continuous
  have hUc : Continuous U := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [Real.dist_eq] using hU x y).continuous
  -- Rescale the contractions so the image lies in `[-1, 1] × [-1, 1]` and each coordinate
  -- projection fills `[-1, 1]`.
  let S : ℂ → ℂ := fun z ↦ ⟨T z.re / (33 / 20) - 1, U z.im / (33 / 20) - 1⟩
  have hSc : Continuous S := by
    have : S = fun z ↦ Complex.equivRealProdCLM.symm
        (T z.re / (33 / 20) - 1, U z.im / (33 / 20) - 1) :=
      funext fun z ↦ Complex.ext (by simp [S]) (by simp [S])
    rw [this]
    fun_prop
  have hSd : ∀ z w, (33 / 20) * ‖S z - S w‖ ≤ ‖z - w‖ := by
    intro z w
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    have e₁ : (S z - S w).re = (T z.re - T w.re) / (33 / 20) := by simp [S]; ring
    have e₂ : (S z - S w).im = (U z.im - U w.im) / (33 / 20) := by simp [S]; ring
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      e₁, e₂, Complex.sub_re, Complex.sub_im]
    have q₁ := sq_le_sq.2 (hT z.re w.re)
    have q₂ := sq_le_sq.2 (hU z.im w.im)
    ring_nf at q₁ q₂ ⊢
    linarith
  have hunit : ∀ x ∈ Icc (0 : ℝ) (33 / 10), |x / (33 / 20) - 1| ≤ 1 := fun x hx ↦ by
    obtain ⟨hx₁, hx₂⟩ := hx
    have h₁ : x / (33 / 20) ≤ 2 := by rw [div_le_iff₀ (by norm_num)]; linarith
    have h₂ : 0 ≤ x / (33 / 20) := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hfill : ∀ x : ℝ, |x| ≤ 1 → (33 / 20) * (x + 1) ∈ Icc (0 : ℝ) (33 / 10) := fun x hx ↦ by
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    constructor <;> linarith
  obtain ⟨μ, hμ, hμK, hint, hne, hlow⟩ := exists_measure_energy_ge (hE.image hSc)
    (by rintro _ ⟨z, -, rfl⟩; exact hunit _ (hTm _))
    (by rintro _ ⟨z, -, rfl⟩; exact hunit _ (hUm _))
    (fun x hx ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hTs _ (hfill x hx)
      exact ⟨S z, ⟨z, hz, rfl⟩, by simp only [S, hzx]; ring⟩)
    (fun x hx ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := hUs _ (hfill x hx)
      exact ⟨S z, ⟨z, hz, rfl⟩, by simp only [S, hzx]; ring⟩)
  obtain ⟨R, hR⟩ := hE.isBounded.exists_norm_le
  have hR' : ∀ z ∈ levelSet f, ‖z‖ ≤ max R 1 := fun z hz ↦ (hR z hz).trans (le_max_left _ _)
  have hup := energy_le (K := S '' levelSet f) (ℓ := 33 / 20) (C := max R 1 ^ f.natDegree)
    (by norm_num) (pow_pos (lt_max_of_lt_right one_pos) _) (fun N w hw ↦ by
      choose z hz hzw using hw
      refine le_trans ?_ (prod_dist_le hf (natDegree_pos_iff_degree_pos.2 hdeg)
        (le_max_right R 1) hR' N z hz)
      gcongr with i _ j _
      rw [← hzw i, ← hzw j]
      exact hSd _ _) μ hμK hint hne
  -- The energy bounds give `(33 / 20) ^ 4 ≤ 8 * exp (-7 / 64)`, which is false.
  have hcontra : 4 * Real.log (33 / 20) ≤ 3 * Real.log 2 - 7 / 64 := by linarith
  have h65 : Real.log ((33 / 20) ^ 4 / 2 ^ 3) = 4 * Real.log (33 / 20) - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlb := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (33 / 20) ^ 4 / 2 ^ 3 by norm_num)
  rw [h65] at hlb
  norm_num at hlb hcontra
  linarith

end Helpers

section
open MeasureTheory Polynomial
open scoped ENNReal

/-- Its disproof (companion). -/
def disprovedConjecture : Prop := ¬ conjecture

end

/-- **Some projection of a polynomial sublevel set has length at most 3.3.**
For every monic polynomial $f \in \mathbb{C}[X]$ of degree at least $1$ there exists a unit complex
number $u$, $|u| = 1$, such that the orthogonal projection of
$\{ z \in \mathbb{C} : |f(z)| \le 1 \}$ onto the real line $\mathbb{R}u$ has one-dimensional
Hausdorff measure at most $3.3$.

Source: Per Erdős Problems #1043 (erdosproblems.com/1043, https://www.erdosproblems.com/1043,
read 28 November 2026), Ch. Pommerenke [Po61] proved that for every monic non-constant $f$ there
is a line onto which the projection of $\{ z : |f(z)| \le 1 \}$ has measure at most $3.3$. -/
public theorem weakVariant_holds : weakVariant
    := by
  intro f hf hdeg
  have hnum : (3.3 : ℝ≥0∞) = ENNReal.ofReal (33 / 10) := by
    rw [ENNReal.ofScientific_eq_coe_ofScientific, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_ofScientific]
    norm_num
  rw [hnum]
  by_contra! hcon
  refine not_both_long hf (zero_lt_one.trans_le hdeg) ?_ ?_
  · have h := (hcon 1 (by simp)).le.trans (projectionLength_le f (by simp))
    have he : (fun z : ℂ ↦ inner ℝ 1 z) = Complex.re := funext fun z ↦ by simp [Complex.inner]
    rwa [he] at h
  · have h := (hcon Complex.I (by simp)).le.trans (projectionLength_le f (by simp))
    have he : (fun z : ℂ ↦ inner ℝ Complex.I z) = Complex.im :=
      funext fun z ↦ by simp [Complex.inner]
    rwa [he] at h

end MathlibExt.Analysis.ErdosProblem1043Wanted
