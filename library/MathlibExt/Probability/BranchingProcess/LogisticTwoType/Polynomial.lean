/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Equation
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Extending the agreement of weighted observations

Suppose two realizations of one regime agree in law on a nonempty finite observation vector.
Weighting by a bounded continuous function of that vector, the moment differences in the chosen
coordinate start at zero at the last observation. The comparison principle preserves this
equality. Uniform polynomial approximation on the unit interval then gives equality for any
continuous test at a later time.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Realization

noncomputable section

universe u v

variable {R : Regime} {X : Realization.{u} R} {Y : Realization.{v} R} {ι : Type} [Finite ι]
    {r : ι → ℝ≥0} (G : BoundedContinuousFunction (ι → ℝ) ℝ)

private lemma observation_eq (h : X.P.map (X.vector r) = Y.P.map (Y.vector r))
    (i : ι) {f : ℝ → ℝ} (hf : Continuous f) :
    X.weighted r G f (r i) = Y.weighted r G f (r i) := by
  let F (z : ι → ℝ) := G z * f (z i)
  have hm : Continuous F := G.continuous.mul (hf.comp (continuous_apply i))
  have hh := congrArg (fun μ : Measure (ι → ℝ) => ∫ z, F z ∂μ) h
  rw [integral_map (X.measurable_vector _).aemeasurable hm.aestronglyMeasurable,
    integral_map (Y.measurable_vector _).aemeasurable hm.aestronglyMeasurable] at hh
  unfold weighted
  rw [Real.toNNReal_coe]
  exact hh

private lemma agree_powers {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hm : Set.MapsTo a (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1)) {H : MomentSystem}
    (hg : ∀ n w, R.generator (fun y => a y ^ n) w = H.apply n (fun j => a w ^ j))
    (h : X.P.map (X.vector r) = Y.P.map (Y.vector r)) (i : ι) (hr : ∀ j, r j ≤ r i)
    {t : ℝ≥0} (ht : r i ≤ t) (n : ℕ) :
    X.weighted r G (fun y => a y ^ n) t = Y.weighted r G (fun y => a y ^ n) t := by
  let g (n : ℕ) (u : ℝ) := X.weighted r G (fun y => a y ^ n) u -
    Y.weighted r G (fun y => a y ^ n) u
  have hc (n) : Continuous (g n) := (X.continuous_weighted r G (ha.continuous.pow n)).sub
    (Y.continuous_weighted r G (ha.continuous.pow n))
  have hb (n u) (_ : (r i : ℝ) ≤ u) : |g n u| ≤ ‖G‖ + ‖G‖ :=
    (abs_sub ..).trans (add_le_add (X.power_bound r G hm n u) (Y.power_bound r G hm n u))
  have h₀ (n) : g n (r i) = 0 :=
    sub_eq_zero.mpr (observation_eq G h i (ha.continuous.pow n))
  have hd (n) (u : ℝ) (hu : (r i : ℝ) < u) :
      HasDerivAt (g n) (H.apply n (fun j => g j u)) u := by
    convert (X.power_derivative r G hr ha hg n hu).sub
      (Y.power_derivative r G hr ha hg n hu) using 1
    unfold MomentSystem.apply g
    ring
  exact sub_eq_zero.mp (H.zero (r i).coe_nonneg hc hb h₀ hd n (T := t) ht)

private lemma add_poly {a : ℝ → ℝ} (ha : Continuous a) {t : ℝ} (Z : Realization R)
    (p q : Polynomial ℝ) :
      Z.weighted r G (fun y => (p + q).eval (a y)) t =
        Z.weighted r G (fun y => p.eval (a y)) t + Z.weighted r G (fun y => q.eval (a y)) t := by
    unfold weighted
    simp only [Polynomial.eval_add, mul_add]
    exact integral_add (Z.integrable_weighted r G (p.continuous.comp ha) _)
      (Z.integrable_weighted r G (q.continuous.comp ha) _)

omit [Finite ι] in
private lemma monomial_poly {a : ℝ → ℝ} {t : ℝ} (Z : Realization R) (n : ℕ) (b : ℝ) :
      Z.weighted r G (fun y => (Polynomial.monomial n b).eval (a y)) t =
        b * Z.weighted r G (fun y => a y ^ n) t := by
    unfold weighted
    simp only [Polynomial.eval_monomial, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by dsimp; ring)

private lemma agree_polynomials {a : ℝ → ℝ} (ha : Continuous a) {t : ℝ}
    (h : ∀ n : ℕ, X.weighted r G (fun y => a y ^ n) t =
      Y.weighted r G (fun y => a y ^ n) t) (p : Polynomial ℝ) :
    X.weighted r G (fun y => p.eval (a y)) t = Y.weighted r G (fun y => p.eval (a y)) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_poly G ha X, add_poly G ha Y, hp, hq]
  | monomial n b => rw [monomial_poly G X, monomial_poly G Y, h]

private lemma estimate (X : Realization R) (r : ι → ℝ≥0) {t : ℝ}
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ δ) :
    dist (X.weighted r G f t) (X.weighted r G g t) ≤ ‖G‖ * δ := by
  unfold weighted
  rw [dist_eq_norm, ← integral_sub
    (X.integrable_weighted r G hf _) (X.integrable_weighted r G hg _)]
  refine (norm_integral_le_of_norm_le_const (C := ‖G‖ * δ) ?_).trans (by simp)
  refine .of_forall fun ω => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (G.norm_coe_le_norm _)
    (by rw [Real.norm_eq_abs]; exact he _ (X.mem ..)) (norm_nonneg _) (norm_nonneg _)

/-- Two realizations of a common regime with equal laws of a nonempty finite observation vector
have equal weighted expectations of any continuous test at or after the last observation. The
multiplier is any bounded continuous function of the vector. The two spaces may have different
universes. -/
theorem weighted_eq (h : X.P.map (X.vector r) = Y.P.map (Y.vector r))
    (i : ι) (hr : ∀ j, r j ≤ r i) {t : ℝ≥0} (ht : r i ≤ t)
    {f : ℝ → ℝ} (hf : Continuous f) :
    X.weighted r G f t = Y.weighted r G f t := by
  obtain ⟨H, a, _, ha, hi, hm, hg⟩ := R.exists_momentSystem
  have hp := agree_powers G ha hm hg h i hr ht
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  by_contra! hne
  let D := dist (X.weighted r G f t) (Y.weighted r G f t)
  let δ := D / 2 / (‖G‖ + 1)
  have hd : 0 < δ := div_pos (half_pos hne) (by positivity)
  obtain ⟨p, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (f ∘ a)
    (hf.comp ha.continuous).continuousOn δ hd
  let g (x : ℝ) := p.eval (a x)
  have hg' : Continuous g := p.continuous.comp ha.continuous
  have he (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) : |g x - f x| ≤ δ := by
    simpa only [Function.comp_apply, hi x, g] using (hq (a x) (hm hx)).le
  have heq : X.weighted r G g t = Y.weighted r G g t :=
    agree_polynomials G ha.continuous hp p
  have h₁ := estimate G X r (t := t) hg' hf he
  have h₂ := estimate G Y r (t := t) hg' hf he
  have ht' := dist_triangle_left (X.weighted r G f t) (Y.weighted r G f t) (X.weighted r G g t)
  have hu : (‖G‖ + 1) * δ = D / 2 := mul_div_cancel₀ _ (by positivity)
  rw [heq] at h₁ ht'
  unfold D at hu
  linarith [dist_comm (X.weighted r G f t) (Y.weighted r G g t),
    dist_comm (Y.weighted r G f t) (Y.weighted r G g t)]

end

end MathlibExt.Probability.LogisticBranching.Realization
