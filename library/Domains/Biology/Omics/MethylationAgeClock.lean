/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.Statistics.ElasticNet
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Elastic-net methylation age clock

Horvath regresses transformed chronological age on an intercept and methylation beta values.
The age transformation is logarithmic up to adulthood (20 years for the human clock) and
linear thereafter. The logarithmic formula extends to ages strictly greater than `-1`;
its inverse can therefore return a prenatal age for a sufficiently low score. No meaning is
assigned to the totalized forward formula at or below `-1`.

The Gaussian elastic-net criterion used here uses half the mean squared error and does not penalize
the intercept. It is the raw-scale criterion: slopes multiply unstandardized beta values and
are penalized in those units. In Additional file 2, Horvath calls `glmnet` with its default
`standardize = TRUE`: the penalty acts on slopes for standardized predictors, then coefficients
are returned on the original scale. Back-transformation preserves that model's predictions;
it does not in general give the minimizer of the raw-scale criterion at the same penalty weight.

The paper considers 21,369 CpGs common to two arrays with fewer than ten missing
values. It fixes the mixing parameter at `0.5`; cross-validation selects the penalty weight
`0.02255706` (reported as `0.0226` in the main text). The 353 nonzero fitted coefficients are
an empirical result, not a constraint on the optimization problem.

## References

* S. Horvath, “DNA methylation age of human tissues and cell types”, *Genome Biology* 14
  (2013), R115, Materials and methods and Additional file 2, “Explicit details on the definition
  of DNAm age”. <https://doi.org/10.1186/gb-2013-14-10-r115> (PMC4015143).
-/

@[expose] public section

open Set
open MathlibExt.Probability.Statistics.ElasticNet

namespace Domains.Biology.Omics.MethylationAgeClock

/-- The change from logarithmic to linear calibration in Horvath's human clock occurs at
`humanAdultAge = 20` years. -/
def humanAdultAge : ℝ := 20

/-- For adult age `a` and chronological age `t` in years, `calibrate a t` is
`log(t + 1) − log(a + 1)` if `t ≤ a`, and `(t − a)/(a + 1)` if `t > a`. Only `t > −1`
has an age interpretation; values at `t ≤ −1` are those of the totalized formula, not ages. -/
noncomputable def calibrate (adultAge t : ℝ) : ℝ :=
  if t ≤ adultAge then Real.log (t + 1) - Real.log (adultAge + 1)
  else (t - adultAge) / (adultAge + 1)

/-- For adult age `a` and real score `y`, `uncalibrate a y` is `(a + 1) exp(y) − 1`
if `y ≤ 0`, and `(a + 1)y + a` if `y > 0`. For `0 < a` it inverts the calibration on ages
strictly above `−1` year. -/
noncomputable def uncalibrate (adultAge y : ℝ) : ℝ :=
  if y ≤ 0 then (adultAge + 1) * Real.exp y - 1 else (adultAge + 1) * y + adultAge

/-- For every real `a`, the forward formula gives `calibrate a a = 0`. -/
@[simp] theorem calibrate_self (a : ℝ) : calibrate a a = 0 := by simp [calibrate]

/-- For a nonnegative adult age `0 ≤ a`, the transformed value at birth is
`calibrate a 0 = −log(a + 1)`. -/
theorem calibrate_zero {a : ℝ} (ha : 0 ≤ a) : calibrate a 0 = -Real.log (a + 1) := by
  simp [calibrate, ha]

/-- For every real `a`, score zero gives `uncalibrate a 0 = a`. -/
@[simp] theorem uncalibrate_zero (a : ℝ) : uncalibrate a 0 = a := by simp [uncalibrate]

private theorem hasDerivAt_splice {f g : ℝ → ℝ} {a x l r : ℝ} (hl : HasDerivAt f l x)
    (hr : HasDerivAt g r x) (hv : f a = g a) (hd : x = a → l = r) :
    HasDerivAt (fun z => if z ≤ a then f z else g z) (if x ≤ a then l else r) x := by
  rcases lt_trichotomy x a with h | rfl | h
  · rw [ite_eq_left h.le]
    exact hl.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun z hz => ite_eq_left hz.le)
  · simp only [le_refl, ite_true]
    have hleft : HasDerivWithinAt (fun z => if z ≤ x then f z else g z) l (Iic x) x :=
      hl.hasDerivWithinAt.congr (fun _ hz => ite_eq_left hz) (ite_eq_left le_rfl)
    rw [← hd rfl] at hr
    have hright : HasDerivWithinAt (fun z => if z ≤ x then f z else g z) l (Ioi x) x :=
      hr.hasDerivWithinAt.congr (fun _ (hz : x < _) => ite_eq_right hz.not_ge)
        ((ite_eq_left le_rfl).trans hv)
    simpa only [Iic_union_Ioi, hasDerivWithinAt_univ] using hleft.union hright
  · rw [ite_eq_right h.not_ge]
    exact hr.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun z hz => ite_eq_right hz.not_ge)

/-- For any real `a` and age `t > −1`, the derivative of `calibrate a` at `t` is
`1/(min(t, a) + 1)`. In particular, at the join `t = a > −1` it is `1/(a + 1)`. -/
theorem hasDerivAt_calibrate {a t : ℝ} (ht : -1 < t) :
    HasDerivAt (calibrate a) (1 / (min t a + 1)) t := by
  have hl := (((hasDerivAt_id t).add_const 1).log (by dsimp; linarith)).sub_const
    (Real.log (a + 1))
  have hr := ((hasDerivAt_id t).sub_const a).div_const (a + 1)
  have h := hasDerivAt_splice (a := a) hl hr (by simp) (by rintro rfl; rfl)
  unfold calibrate
  by_cases hta : t ≤ a
  · simpa [hta, min_eq_left hta] using h
  · simpa [hta, min_eq_right (le_of_not_ge hta)] using h

/-- For every real adult-age parameter `a` and score `y`, the derivative of
`uncalibrate a` at `y` is `(a + 1) exp(min(y, 0))`, including `a + 1` at the join `y = 0`. -/
theorem hasDerivAt_uncalibrate (a y : ℝ) :
    HasDerivAt (uncalibrate a) ((a + 1) * Real.exp (min y 0)) y := by
  have hl := ((Real.hasDerivAt_exp y).const_mul (a + 1)).sub_const 1
  have hr := ((hasDerivAt_id y).const_mul (a + 1)).add_const a
  have h := hasDerivAt_splice (a := 0) hl hr (by simp) (by rintro rfl; simp)
  unfold uncalibrate
  by_cases hy : y ≤ 0
  · simpa [hy, min_eq_left hy] using h
  · simpa [hy, min_eq_right (le_of_not_ge hy)] using h

/-- For a positive adult age `0 < a`, `calibrate a` is continuously differentiable on
`(−1, ∞)`. -/
theorem contDiffOn_calibrate {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (calibrate a) (Ioi (-1)) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi _)]
  refine ⟨fun t ht => (hasDerivAt_calibrate ht).differentiableAt.differentiableWithinAt, ?_⟩
  have h : ContinuousOn (fun t : ℝ => 1 / (min t a + 1)) (Ioi (-1)) :=
    continuousOn_const.div ((continuous_id.min continuous_const).add continuous_const).continuousOn
      (fun t (ht : -1 < t) => ne_of_gt (by have := lt_min ht (show -1 < a by linarith); linarith))
  exact h.congr fun t ht => (hasDerivAt_calibrate ht).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ioi _ t ht)

/-- For every real `a`, `uncalibrate a` is continuously differentiable on `ℝ`. -/
theorem contDiff_uncalibrate (a : ℝ) : ContDiff ℝ 1 (uncalibrate a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_uncalibrate a y).differentiableAt, ?_⟩
  simp_rw [funext fun y => (hasDerivAt_uncalibrate a y).deriv]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.min continuous_const))

/-- For `0 < a` and every real score `y`, the derivative of `uncalibrate a` at `y` is
strictly positive. -/
theorem deriv_uncalibrate_pos {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 < deriv (uncalibrate a) y := by
  rw [(hasDerivAt_uncalibrate a y).deriv]
  positivity

/-- For `0 < a`, `uncalibrate a` is strictly increasing on all real scores. -/
theorem strictMono_uncalibrate {a : ℝ} (ha : 0 < a) : StrictMono (uncalibrate a) :=
  strictMono_of_deriv_pos (deriv_uncalibrate_pos ha)

/-- For a positive adult age `0 < a`, `calibrate a` is strictly increasing on ages
`t > −1`. -/
theorem strictMonoOn_calibrate {a : ℝ} (ha : 0 < a) : StrictMonoOn (calibrate a) (Ioi (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (contDiffOn_calibrate ha).continuousOn
  intro t ht
  have h : -1 < t := interior_subset ht
  rw [(hasDerivAt_calibrate h).deriv]
  exact one_div_pos.mpr (by have := lt_min h (show -1 < a by linarith); linarith)

/-- For `0 < a`, `calibrate a` is continuous on the nonnegative age domain `[0, ∞)`,
including at birth. -/
theorem continuousOn_calibrate_nonneg {a : ℝ} (ha : 0 < a) :
    ContinuousOn (calibrate a) (Ici 0) :=
  (contDiffOn_calibrate ha).continuousOn.mono fun _ (ht : 0 ≤ _) => lt_of_lt_of_le (by norm_num) ht

/-- For `0 < a` and any real score `y`, `−1 < uncalibrate a y`. -/
theorem neg_one_lt_uncalibrate {a : ℝ} (ha : 0 < a) (y : ℝ) : -1 < uncalibrate a y := by
  unfold uncalibrate
  split_ifs with hy
  · linarith [mul_pos (show 0 < a + 1 by linarith) (Real.exp_pos y)]
  · have := mul_pos (show 0 < a + 1 by linarith) (lt_of_not_ge hy)
    linarith

/-- For `0 < a` and any real score `y`, `calibrate a (uncalibrate a y) = y`. -/
theorem calibrate_uncalibrate {a : ℝ} (ha : 0 < a) (y : ℝ) :
    calibrate a (uncalibrate a y) = y := by
  have hp : 0 < a + 1 := by linarith
  by_cases hy : y ≤ 0
  · have h := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hy) hp.le
    have hh : (a + 1) * Real.exp y - 1 ≤ a := by linarith
    simp [uncalibrate, calibrate, hy, hh, Real.log_mul hp.ne' (Real.exp_pos _).ne']
  · have h := mul_pos hp (lt_of_not_ge hy)
    have hh : ¬ (a + 1) * y + a ≤ a := by linarith
    simp [uncalibrate, calibrate, hy, hh, hp.ne']

/-- For `0 < a` and an age `t > −1`, `uncalibrate a (calibrate a t) = t`. -/
theorem uncalibrate_calibrate {a t : ℝ} (ha : 0 < a) (ht : -1 < t) :
    uncalibrate a (calibrate a t) = t :=
  (strictMonoOn_calibrate ha).injOn (neg_one_lt_uncalibrate ha _) ht (calibrate_uncalibrate ha _)

/-- For `0 < a`, `calibrate a` maps `(−1, ∞)` bijectively onto `ℝ`. -/
theorem bijOn_calibrate {a : ℝ} (ha : 0 < a) : BijOn (calibrate a) (Ioi (-1)) univ :=
  ⟨fun _ _ => trivial, (strictMonoOn_calibrate ha).injOn,
    fun y _ => ⟨uncalibrate a y, neg_one_lt_uncalibrate ha y, calibrate_uncalibrate ha y⟩⟩

/-- For `0 < a`, `calibrate a` maps `[0, ∞)` bijectively onto `[−log(a + 1), ∞)`. -/
theorem bijOn_calibrate_nonneg {a : ℝ} (ha : 0 < a) :
    BijOn (calibrate a) (Ici 0) (Ici (-Real.log (a + 1))) := by
  have hz : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-1) := fun _ ht => lt_of_lt_of_le hz ht
  rw [← calibrate_zero ha.le]
  refine ⟨fun t ht => (strictMonoOn_calibrate ha).monotoneOn hz (hsub ht) ht,
    (strictMonoOn_calibrate ha).injOn.mono hsub, fun y hy => ?_⟩
  refine ⟨uncalibrate a y, ?_, calibrate_uncalibrate ha _⟩
  exact ((strictMonoOn_calibrate ha).le_iff_le hz (neg_one_lt_uncalibrate ha y)).mp
    ((calibrate_uncalibrate ha y).symm ▸ hy)

/-- For `0 < a`, `calibrate a` is concave on the age interval `(−1, ∞)`. -/
theorem concaveOn_calibrate {a : ℝ} (ha : 0 < a) : ConcaveOn ℝ (Ioi (-1)) (calibrate a) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi _) (contDiffOn_calibrate ha).continuousOn
  · intro t ht
    exact (hasDerivAt_calibrate (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro s hs t ht hst
  have hs' : -1 < s := interior_subset hs
  rw [(hasDerivAt_calibrate hs').deriv, (hasDerivAt_calibrate (interior_subset ht)).deriv]
  apply one_div_le_one_div_of_le _ (add_le_add_left (min_le_min_right a hst) 1)
  have := lt_min hs' (show -1 < a by linarith)
  linarith

/-- For `0 < a`, `uncalibrate a` is convex on the whole real score line. -/
theorem convexOn_uncalibrate {a : ℝ} (ha : 0 < a) : ConvexOn ℝ univ (uncalibrate a) := by
  apply MonotoneOn.convexOn_of_deriv convex_univ (contDiff_uncalibrate a).continuous.continuousOn
  · exact fun t _ => (hasDerivAt_uncalibrate a t).differentiableAt.differentiableWithinAt
  intro s _ t _ hst
  rw [(hasDerivAt_uncalibrate a s).deriv, (hasDerivAt_uncalibrate a t).deriv]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_min_right 0 hst)) (by linarith)

/-- For `0 < a` and any real score `y`, `uncalibrate a y < 0` if and only if
`y < −log(a + 1)`, the score at birth. -/
theorem uncalibrate_neg_iff {a y : ℝ} (ha : 0 < a) :
    uncalibrate a y < 0 ↔ y < -Real.log (a + 1) := by
  have h := (strictMono_uncalibrate ha).lt_iff_lt (a := y) (b := calibrate a 0)
  rwa [uncalibrate_calibrate ha (by norm_num), calibrate_zero ha.le] at h


/-! ## Fitting and predicting age -/

/-- For `N` samples, `P` CpG sites, raw beta values `Xᵢⱼ ∈ [0, 1]`, and ages `tᵢ ≥ 0`,
`(c, b)` is a clock fit exactly when `0 < N`, `0 < a`, `0 < lam`, `0 ≤ α ≤ 1`, and it minimizes
`(1/(2N)) ∑ i, (calibrate a tᵢ − c − ∑ j, Xᵢⱼ bⱼ)² + lam * elasticNetPenalty α b` over all
intercepts and slopes. The penalty uses raw, not standardized, slopes; a minimizer need not be
unique at the lasso endpoint `α = 1`. -/
def IsClockFit {N P : ℕ} (a lam α : ℝ) (X : Fin N → Fin P → Icc (0 : ℝ) 1)
    (age : Fin N → Ici (0 : ℝ)) (θ : ℝ × (Fin P → ℝ)) : Prop :=
  0 < N ∧ 0 < a ∧ 0 < lam ∧ α ∈ Icc (0 : ℝ) 1 ∧
    IsMinOn (elasticNetObjective (fun i j => (X i j : ℝ)) (fun i => calibrate a (age i)) lam α)
      univ θ

/-- For adult age `a`, coefficients `(c, b)` and a profile `x` on finitely many CpG sites,
the predicted age in years is `uncalibrate a (c + ∑ j, xⱼ bⱼ)`. -/
noncomputable def dnamAge {P : ℕ} (a : ℝ) (θ : ℝ × (Fin P → ℝ)) (x : Fin P → ℝ) : ℝ :=
  uncalibrate a (linearScore θ x)

/-- For `0 < a`, every finite real profile `x` and coefficient pair `θ` give
`−1 < dnamAge a θ x`. The age can still be negative: by `uncalibrate_neg_iff` this happens
exactly when the linear score is below `−log(a + 1)`. -/
theorem neg_one_lt_dnamAge {P : ℕ} {a : ℝ} (ha : 0 < a) (θ : ℝ × (Fin P → ℝ))
    (x : Fin P → ℝ) : -1 < dnamAge a θ x := neg_one_lt_uncalibrate ha _

/-- For adult age `a`, coefficients `θ`, a finite real profile `x` and chronological age
`t`, age acceleration is `dnamAge a θ x − t` in years, not a residual on the transformed scale. -/
noncomputable def ageAcceleration {P : ℕ} (a : ℝ) (θ : ℝ × (Fin P → ℝ))
    (x : Fin P → ℝ) (t : ℝ) : ℝ := dnamAge a θ x - t

/-- If `p` and `q` are two clock fits for the same nonempty cohort (`0 < N`), adult age
`0 < a`, penalty weight `0 < lam`, raw beta values in `[0, 1]` and nonnegative ages, then `α < 1`
forces `p = q` in both intercept and slopes. The fit hypotheses already require `0 ≤ α ≤ 1`. -/
theorem IsClockFit.unique {N P : ℕ} {a lam α : ℝ} {X : Fin N → Fin P → Icc (0 : ℝ) 1}
    {age : Fin N → Ici (0 : ℝ)} {p q : ℝ × (Fin P → ℝ)} (hp : IsClockFit a lam α X age p)
    (hq : IsClockFit a lam α X age q) (hα : α < 1) : p = q := by
  obtain ⟨hN, _, hl, hα₀, hmin⟩ := hp
  exact (strictConvexOn_elasticNetObjective hN _ _ hl ⟨hα₀.1, hα⟩).eq_of_isMinOn
    hmin hq.2.2.2.2 trivial trivial

/-- For a nonempty cohort (`0 < N`), positive adult age `0 < a`, positive penalty
weight `0 < lam`, and `0 ≤ α < 1`, any matrix of beta values in `[0, 1]` and nonnegative
chronological ages admits exactly one raw-scale clock fit, jointly in the intercept and slopes.
No rank assumption on the methylation design is needed. -/
theorem existsUnique_isClockFit {N P : ℕ} (hN : 0 < N) {a lam α : ℝ} (ha : 0 < a)
    (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) (X : Fin N → Fin P → Icc (0 : ℝ) 1)
    (age : Fin N → Ici (0 : ℝ)) : ∃! θ, IsClockFit a lam α X age θ := by
  obtain ⟨p, hp, hu⟩ := existsUnique_isMinOn_elasticNetObjective hN
    (fun i j => (X i j : ℝ)) (fun i => calibrate a (age i)) hl hα
  exact ⟨p, ⟨hN, ha, hl, ⟨hα.1, hα.2.le⟩, hp⟩, fun q hq => hu q hq.2.2.2.2⟩

end Domains.Biology.Omics.MethylationAgeClock
