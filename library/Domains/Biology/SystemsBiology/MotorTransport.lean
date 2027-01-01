/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Speed and stall load of two identical motors

The state variable averaged here is the signed separation, not the absolute position of the
cargo. The two effective models use either the force–velocity curve itself or its Gaussian
average. Stationarity of the separation density is expressed by zero probability current.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace MotorTransport

-- Pair x with a − x. The centered Gaussian and the symmetric response both favor the point
-- closer to zero, with strict inequality on a neighborhood of zero.
private theorem gaussian_pair_gap {a M : ℝ} {v : ℝ≥0} (ha : a ≠ 0) (hv : 0 < v)
    {η : ℝ → ℝ} (hcont : Continuous η) (hb : ∀ x, ‖η x‖ ≤ M)
    (hmono : ∀ x y, |x| ≤ |y| → η y ≤ η x) (hmax : η a < η 0) :
    (∫ x : ℝ, η x * gaussianPDFReal 0 v (a - x)) <
      ∫ x : ℝ, η x * gaussianPDFReal 0 v x := by
  let K := gaussianPDFReal 0 v
  have hc : Continuous K := by unfold K gaussianPDFReal; fun_prop
  have hki : Integrable K volume := integrable_gaussianPDFReal _ _
  have hlt {x y : ℝ} (h : |x| < |y|) : K y < K x := by
    simp only [K, gaussianPDFReal, sub_zero]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg (sq_lt_sq.mpr h))
      (by positivity))
  have hle {x y : ℝ} (h : |x| ≤ |y|) : K y ≤ K x := by
    simp only [K, gaussianPDFReal, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq.mpr h))
      (by positivity))
  let d (x : ℝ) := η x * K x - η x * K (a - x)
  have h₁ := hki.bdd_mul hcont.aestronglyMeasurable (ae_of_all volume hb)
  have h₂ := (hki.comp_sub_left a).bdd_mul hcont.aestronglyMeasurable (ae_of_all volume hb)
  have hd : Integrable d volume := h₁.sub h₂
  have hpair (x : ℝ) : d x + d (a - x) = (η x - η (a - x)) * (K x - K (a - x)) := by
    simp only [d, sub_sub_cancel]
    ring
  have hpos : 0 < ∫ x : ℝ, d x + d (a - x) := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) ?_ (hd.add (hd.comp_sub_left a)) ?_ ?_
    · unfold d; fun_prop
    · intro x
      change 0 ≤ d x + d (a - x)
      rw [hpair]
      rcases le_total |x| |a - x| with h | h
      · exact mul_nonneg (sub_nonneg.mpr (hmono _ _ h)) (sub_nonneg.mpr (hle h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono _ _ h))
          (sub_nonpos.mpr (hle h))
    · rw [hpair, sub_zero]
      exact (mul_pos (sub_pos.mpr hmax) (sub_pos.mpr (hlt (by simpa using abs_pos.mpr ha)))).ne'
  rw [integral_add hd (hd.comp_sub_left a), integral_sub_left_eq_self d volume a] at hpos
  have he : 0 < ∫ x, d x := by linarith
  unfold d at he
  rw [integral_sub h₁ h₂] at he
  exact sub_pos.mp he

/-- A bounded continuous strictly decreasing response, with `g(0) = 1` and `g(1) = 0`.
For some `0 < b < 1/2` the second derivative is negative on `x ≤ b` and positive on
`x ≥ 1−b`. For `x > 0`, the sum `g(x) + g(−x)` is nonincreasing in `x`, and
`g(1+x) + g(1−x)` is nondecreasing. No bound on higher derivatives is required. -/
def Admissible (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ StrictAnti g ∧ (∃ M : ℝ, ∀ x, ‖g x‖ ≤ M) ∧ g 0 = 1 ∧ g 1 = 0 ∧
    (∃ b ∈ Ioo (0 : ℝ) (1 / 2), (∀ x ≤ b, deriv^[2] g x < 0) ∧
      ∀ x ≥ 1 - b, 0 < deriv^[2] g x) ∧
    AntitoneOn (fun x => g x + g (-x)) (Ioi 0) ∧
    MonotoneOn (fun x => g (1 + x) + g (1 - x)) (Ioi 0)

private structure Response (g : ℝ → ℝ) (M : ℝ) : Prop where
  cont : Continuous g
  anti : StrictAnti g
  bound : ∀ x, ‖g x‖ ≤ M

variable {g : ℝ → ℝ} {M s ρ : ℝ}

-- Strict curvature near the center makes the midpoint comparison strict. Beyond that
-- neighborhood, weak monotonicity of the reflected sums suffices.
private theorem reflected (hg : Admissible g) {x : ℝ} (hx : x ≠ 0) :
    g x + g (-x) < 2 * g 0 ∧ 2 * g 1 < g (1 + x) + g (1 - x) := by
  obtain ⟨hc, _, _, _, _, ⟨b, hb, hneg, hpos⟩, h0, h1⟩ := hg
  let y := min |x| b
  have hy : 0 < y := lt_min (abs_pos.mpr hx) hb.1
  have hyb : y ≤ b := min_le_right _ _
  have hya : y ≤ |x| := min_le_left _ _
  have conc := strictConcaveOn_of_deriv2_neg' (convex_Iic b) hc.continuousOn hneg
  have conv := strictConvexOn_of_deriv2_pos' (convex_Ici (1 - b)) hc.continuousOn hpos
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have he : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have ha := conc.2 (show y ∈ Iic b from hyb) (show -y ∈ Iic b from mem_Iic.mpr (by linarith))
    (by linarith) hh hh he
  have hd := conv.2 (show 1 + y ∈ Ici (1 - b) from mem_Ici.mpr (by linarith))
    (show 1 - y ∈ Ici (1 - b) from mem_Ici.mpr (by linarith)) (by linarith) hh hh he
  simp only [smul_eq_mul, show 1 / 2 * y + 1 / 2 * -y = 0 by ring] at ha
  simp only [smul_eq_mul, show 1 / 2 * (1 + y) + 1 / 2 * (1 - y) = 1 by ring] at hd
  have hb₀ : g |x| + g (-|x|) < 2 * g 0 :=
    lt_of_le_of_lt (h0 hy (abs_pos.mpr hx) hya) (by dsimp; linarith)
  have hb₁ : 2 * g 1 < g (1 + |x|) + g (1 - |x|) :=
    lt_of_lt_of_le (by dsimp; linarith) (h1 hy (abs_pos.mpr hx) hya)
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [abs_of_neg hn, neg_neg] at hb₀
    rw [abs_of_neg hn, sub_neg_eq_add, ← sub_eq_add_neg] at hb₁
    exact ⟨by rwa [add_comm] at hb₀, by rwa [add_comm] at hb₁⟩
  · rw [abs_of_pos hp] at hb₀ hb₁
    exact ⟨hb₀, hb₁⟩

/-- The response averaged over a normal force of mean `m` and variance `v`. At variance
zero the force is deterministic. As usual for the Bochner integral a nonintegrable function
has integral zero. -/
def gaussianResponse (g : ℝ → ℝ) (v : ℝ≥0) (m : ℝ) : ℝ :=
  ∫ x, g x ∂gaussianReal m v

private theorem Response.translate (hg : Response g M) (v : ℝ≥0) (a : ℝ) :
    gaussianResponse g v a = ∫ x, g (x + a) ∂gaussianReal 0 v := by
  rw [← integral_map (φ := fun x : ℝ => x + a) (by fun_prop) hg.cont.aestronglyMeasurable,
    gaussianReal_map_add_const, zero_add]
  rfl

private theorem Response.smooth (hg : Response g M) (v : ℝ≥0) :
    Response (gaussianResponse g v) M := by
  have hc := hg.cont
  have hi (a : ℝ) : Integrable (fun x => g (x + a)) (gaussianReal 0 v) :=
    (integrable_const M).mono' (by fun_prop) (ae_of_all _ fun x => hg.bound (x + a))
  constructor
  · rw [show gaussianResponse g v = _ from funext (hg.translate v)]
    exact continuous_of_dominated (bound := fun _ => M) (fun a => by fun_prop)
      (fun a => ae_of_all _ fun x => hg.bound (x + a)) (integrable_const _)
      (ae_of_all _ fun x => by fun_prop)
  · intro a b hab
    rw [hg.translate, hg.translate, ← sub_pos, ← integral_sub (hi a) (hi b)]
    have hp (x : ℝ) : 0 < g (x + a) - g (x + b) :=
      sub_pos.mpr (hg.anti (by linarith : x + a < x + b))
    have hi' : Integrable (fun x => g (x + a) - g (x + b)) (gaussianReal 0 v) :=
      (hi a).sub (hi b)
    have hs : Function.support (fun x => g (x + a) - g (x + b)) = univ :=
      eq_univ_of_forall fun x => (hp x).ne'
    rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi', hs, measure_univ]
    exact one_pos
  · intro a
    simpa [gaussianResponse] using norm_integral_le_of_norm_le_const
      (μ := gaussianReal a v) (ae_of_all _ hg.bound)

private theorem Response.pair_integral (hg : Response g M) {v : ℝ≥0} (hv : 0 < v) (a : ℝ) :
    gaussianResponse g v a + gaussianResponse g v (-a) =
      ∫ x, (g x + g (-x)) * gaussianPDFReal 0 v (a - x) := by
  have hi : Integrable g (gaussianReal a v) :=
    (integrable_const M).mono' hg.cont.aestronglyMeasurable (ae_of_all _ hg.bound)
  have hc := hg.cont
  have hj : Integrable (fun x => g (-x)) (gaussianReal a v) :=
    (integrable_const M).mono' (by fun_prop) (ae_of_all _ fun x => hg.bound (-x))
  have he : gaussianResponse g v (-a) = ∫ x, g (-x) ∂gaussianReal a v := by
    have h := integral_map (μ := gaussianReal a v) (φ := fun x : ℝ => 0 - x)
      (by fun_prop) hc.aestronglyMeasurable
    rw [gaussianReal_map_const_sub] at h
    simpa only [zero_sub, gaussianResponse] using h
  rw [he, gaussianResponse, ← integral_add hi hj, integral_gaussianReal_eq_integral_smul hv.ne']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero,
    show (a - x) ^ 2 = (x - a) ^ 2 by ring]
  ring

private theorem Response.gaussian_gap (hg : Response g M) (h : Admissible g) {v : ℝ≥0}
    (hv : 0 < v) {a : ℝ} (ha : a ≠ 0) :
    gaussianResponse g v a + gaussianResponse g v (-a) < 2 * gaussianResponse g v 0 := by
  let η (x : ℝ) := g x + g (-x)
  have he (x : ℝ) : η |x| = η x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · simp [η, abs_of_nonpos hx, add_comm]
  have hm (x y : ℝ) (hxy : |x| ≤ |y|) : η y ≤ η x := by
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · rw [hy]
      · simpa [η, two_mul] using (reflected h hy).1.le
    rw [← he x, ← he y]
    exact h.2.2.2.2.2.2.1 (abs_pos.mpr hx) ((abs_pos.mpr hx).trans_le hxy) hxy
  have hc := hg.cont
  have hb (x : ℝ) : ‖η x‖ ≤ M + M := (norm_add_le _ _).trans
    (add_le_add (hg.bound x) (hg.bound (-x)))
  have hstrict : η a < η 0 := by simpa [η, two_mul] using (reflected h ha).1
  have hg0 := hg.pair_integral hv 0
  rw [neg_zero, ← two_mul] at hg0
  rw [hg.pair_integral hv, hg0]
  simpa only [η, gaussianPDFReal, zero_sub, sub_zero, neg_sq] using
    gaussian_pair_gap ha hv (show Continuous η by unfold η; fun_prop) hb hm hstrict

/-- Drift of the motor at `x` for stallibility `s` when the cargo position has Gaussian
law of mean `z` and variance `v`. The spring load is `s (x − Z)`. A nonintegrable drift
has totalized average zero. -/
def cargoDrift (g : ℝ → ℝ) (s x z : ℝ) (v : ℝ≥0) : ℝ :=
  ∫ y, g (s * (x - y)) ∂gaussianReal z v

private theorem cargo_eq (hg : Continuous g) (s x z : ℝ) (v : ℝ≥0) :
    cargoDrift g s x z v = gaussianResponse g (⟨s ^ 2, sq_nonneg s⟩ * v) (s * (x - z)) := by
  have h := integral_map (μ := gaussianReal z v) (φ := fun y => x - y) (by fun_prop)
    (show AEStronglyMeasurable (fun y => g (s * y)) _ from
      (show Continuous fun y => g (s * y) by fun_prop).aestronglyMeasurable)
  rw [gaussianReal_map_const_sub] at h
  have h' := integral_map (μ := gaussianReal (x - z) v) (φ := fun y => s * y)
    (by fun_prop) hg.aestronglyMeasurable
  rw [gaussianReal_map_const_mul] at h'
  exact h.symm.trans h'.symm

/-- The unnormalized weight of signed separation `r` at load `F`. Its logarithm is the
integral from zero to `r` of the drift `g(s(F+x)/2) − g(s(F−x)/2)` divided by `ρ`. The
stationary model takes a bounded continuous strictly decreasing response, positive stallibility
`s` and positive motor noise `ρ`. Elsewhere the integral and division are totalized. -/
def weight (g : ℝ → ℝ) (s ρ F r : ℝ) : ℝ :=
  Real.exp (-(∫ x in (0 : ℝ)..r, g (s * (F - x) / 2) - g (s * (F + x) / 2)) / ρ)

/-- Normalization of `weight` over all real separations. For a bounded continuous strictly
decreasing response and positive `s, ρ`, the integral in the denominator is finite and positive.
The definition uses total division and totalized integrals otherwise. -/
def density (g : ℝ → ℝ) (s ρ F r : ℝ) : ℝ :=
  weight g s ρ F r / ∫ x, weight g s ρ F x

/-- The instantaneous average of the motor drifts at forces `s(F+r)/2` and `s(F−r)/2`.
Here `F` is the load, `r` is the signed separation and `s` is the stallibility. -/
def pairDrift (g : ℝ → ℝ) (s F r : ℝ) : ℝ :=
  (g (s * (F + r) / 2) + g (s * (F - r) / 2)) / 2

/-- The effective speed of two attached motors at load `F`, with stallibility `s` and
motor noise `ρ`. Average `pairDrift` against the stationary separation density. For the
fluctuating cargo model the response argument itself is a Gaussian average. This is a
stationary average for bounded continuous strictly decreasing responses and `s, ρ > 0`.
A nonintegrable integrand gives zero. -/
def speed (g : ℝ → ℝ) (s ρ F : ℝ) : ℝ :=
  ∫ r, pairDrift g s F r * density g s ρ F r

private def gap (g : ℝ → ℝ) (s F r : ℝ) : ℝ :=
  g (s * (F - r) / 2) - g (s * (F + r) / 2)

private theorem Response.gap_mono (hg : Response g M) (hs : 0 < s) (F : ℝ) :
    StrictMono (gap g s F) := by
  intro a b h
  exact sub_lt_sub (hg.anti (by nlinarith : s * (F - b) / 2 < s * (F - a) / 2))
    (hg.anti (by nlinarith : s * (F + a) / 2 < s * (F + b) / 2))

private theorem Response.gap_bound (hg : Response g M) (s F r : ℝ) :
    ‖gap g s F r‖ ≤ M + M :=
  (norm_sub_le _ _).trans (add_le_add (hg.bound _) (hg.bound _))

private theorem Response.drift_bound (hg : Response g M) (s F r : ℝ) :
    ‖pairDrift g s F r‖ ≤ M := by
  unfold pairDrift
  rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((norm_add_le _ _).trans ((add_le_add (hg.bound _) (hg.bound _)).trans_eq (by ring)))

private theorem weight_abs (g : ℝ → ℝ) (s ρ F r : ℝ) :
    weight g s ρ F |r| = weight g s ρ F r := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]
  rw [abs_of_nonpos hr]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) (gap g s F)
  have hn : (fun x => gap g s F (-x)) = fun x => -gap g s F x := by
    funext x
    simp [gap, sub_eq_add_neg]
  rw [hn, intervalIntegral.integral_neg, neg_zero, intervalIntegral.integral_symm 0 (-r)] at h
  change Real.exp (-(∫ x in (0 : ℝ)..-r, gap g s F x) / ρ) = _
  rw [← h]
  rfl

private theorem Response.weight_deriv (hg : Response g M) (s ρ F r : ℝ) :
    HasDerivAt (weight g s ρ F) (weight g s ρ F r * (-gap g s F r / ρ)) r := by
  have hc := hg.cont
  have h : Continuous (gap g s F) := by unfold gap; fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 r)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  exact (hd.neg.div_const ρ).exp

private theorem Response.weight_cont (hg : Response g M) (s ρ F : ℝ) :
    Continuous (weight g s ρ F) :=
  continuous_iff_continuousAt.mpr fun r => (hg.weight_deriv s ρ F r).continuousAt

private theorem Response.weight_load (hg : Response g M) (s ρ r : ℝ) :
    Continuous fun F => weight g s ρ F r := by
  have hc := hg.cont
  have h : Continuous fun F => ∫ x in (0 : ℝ)..r, gap g s F x := by
    apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => M + M)
    · intro F; unfold gap; fun_prop
    · exact fun F => ae_of_all _ fun x _ => hg.gap_bound s F x
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun x _ => by unfold gap; fun_prop
  exact (h.neg.div_const ρ).rexp

private theorem weight_pos (g : ℝ → ℝ) (s ρ F r : ℝ) : 0 < weight g s ρ F r :=
  Real.exp_pos _

private theorem Response.gap_one (hg : Response g M) (hs : 0 < s) (F : ℝ) :
    0 < gap g s F 1 := by
  have h := hg.gap_mono hs F zero_lt_one
  simpa only [show gap g s F 0 = 0 by simp [gap]] using h

-- A lower bound on the gap at separation one gives an exponential tail, uniform over
-- the loads obeying that bound. This does not require an asymptotic slope for g.
private theorem Response.weight_bound (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ)
    {F d : ℝ} (hd : 0 < d) (hF : d ≤ gap g s F 1) (r : ℝ) :
    weight g s ρ F r ≤ Real.exp (d / ρ) * Real.exp (-(d / ρ) * |r|) := by
  have hc := hg.cont
  have hi : Continuous (gap g s F) := by unfold gap; fun_prop
  have hmono := (hg.gap_mono hs F).monotone
  have h0 : gap g s F 0 = 0 := by simp [gap]
  have hnn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ∫ y in (0 : ℝ)..x, gap g s F y :=
    intervalIntegral.integral_nonneg hx fun _ hy => h0 ▸ hmono hy.1
  have hlow : (|r| - 1) * d ≤ ∫ y in (0 : ℝ)..|r|, gap g s F y := by
    rcases le_total |r| 1 with hr | hr
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hd.le).trans (hnn _ (abs_nonneg _))
    have h := intervalIntegral.integral_mono_on (μ := volume) hr (intervalIntegrable_const (c := d))
      (hi.intervalIntegrable _ _) (fun _ hy => hF.trans (hmono hy.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 1)
      (hi.intervalIntegrable 1 |r|)]
    exact h.trans (le_add_of_nonneg_left (hnn 1 zero_le_one))
  rw [← weight_abs g s ρ F r, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -(∫ x in (0 : ℝ)..|r|, gap g s F x) / ρ ≤ _
  exact (div_le_div_of_nonneg_right (neg_le_neg hlow) hρ.le).trans_eq (by ring)

private theorem envelope_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun r : ℝ => Real.exp c * Real.exp (-c * |r|)) volume := by
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun r hr => ?_) measurableSet_Iic
    simp [abs_of_nonpos (mem_Iic.mp hr)]
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun r hr => ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hr)]

private theorem Response.integrable (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    Integrable (weight g s ρ F) volume := by
  have hd := hg.gap_one hs F
  refine (envelope_integrable (div_pos hd hρ)).mono'
    (hg.weight_cont s ρ F).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (weight_pos g s ρ F r).le]
  exact hg.weight_bound hs hρ hd le_rfl r

private theorem Response.mass_pos (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    0 < ∫ r, weight g s ρ F r :=
  integral_pos_of_integrable_nonneg_ne_zero (hg.weight_cont s ρ F) (hg.integrable hs hρ F)
    (fun r => (weight_pos g s ρ F r).le) (weight_pos g s ρ F 0).ne'

private theorem Response.numerator_integrable (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ)
    (F : ℝ) : Integrable (fun r => pairDrift g s F r * weight g s ρ F r) volume := by
  have hc := hg.cont
  exact (hg.integrable hs hρ F).bdd_mul (by unfold pairDrift; fun_prop)
    (ae_of_all _ (hg.drift_bound s F))

private theorem speed_eq (g : ℝ → ℝ) (s ρ F : ℝ) :
    speed g s ρ F = (∫ r, pairDrift g s F r * weight g s ρ F r) / ∫ r, weight g s ρ F r := by
  simp only [speed, density, ← mul_div_assoc, integral_div]

private theorem Response.continuous_speed (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) :
    Continuous (speed g s ρ) := by
  have hc := hg.cont
  refine continuous_iff_continuousAt.mpr fun F => ?_
  let d := gap g s F 1 / 2
  have hd : 0 < d := half_pos (hg.gap_one hs F)
  let B := fun x : ℝ => Real.exp (d / ρ) * Real.exp (-(d / ρ) * |x|)
  have hB : Integrable B volume := envelope_integrable (div_pos hd hρ)
  have hg1 : Continuous fun u => gap g s u 1 := by unfold gap; fun_prop
  have hev : ∀ᶠ u in 𝓝 F, d < gap g s u 1 :=
    hg1.continuousAt.eventually (lt_mem_nhds (half_lt_self (hg.gap_one hs F)))
  have hdom : ∀ᶠ u in 𝓝 F, ∀ᵐ r : ℝ, ‖weight g s ρ u r‖ ≤ B r := by
    filter_upwards [hev] with u hu
    exact ae_of_all _ fun r => (Real.norm_of_nonneg (weight_pos g s ρ u r).le).trans_le
      (hg.weight_bound hs hρ hd hu.le r)
  have hz : ContinuousAt (fun u => ∫ x, weight g s ρ u x) F :=
    continuousAt_of_dominated (Eventually.of_forall fun u =>
      (hg.weight_cont s ρ u).aestronglyMeasurable) hdom hB
      (ae_of_all _ fun r => (hg.weight_load s ρ r).continuousAt)
  have hn : ContinuousAt (fun u => ∫ r, pairDrift g s u r * weight g s ρ u r) F := by
    refine continuousAt_of_dominated (Eventually.of_forall fun u =>
      (hg.numerator_integrable hs hρ u).aestronglyMeasurable) ?_ (hB.const_mul M) ?_
    · filter_upwards [hdom] with u hu
      filter_upwards [hu] with r hr
      rw [norm_mul]
      exact mul_le_mul (hg.drift_bound s u r) hr (norm_nonneg _) ((norm_nonneg _).trans
        (hg.bound 0))
    · refine ae_of_all _ fun r => ContinuousAt.mul ?_ (hg.weight_load s ρ r).continuousAt
      unfold pairDrift; fun_prop
  rw [show speed g s ρ = _ from funext (speed_eq g s ρ)]
  exact hn.div hz (hg.mass_pos hs hρ F).ne'

/-- A positive, normalized density of separation with zero probability current at each
point. The drift is the first motor's speed minus the second's, and the diffusion coefficient
in the forward equation is `ρ` (noise amplitude `√(2ρ)`). -/
def Stationary (g : ℝ → ℝ) (s ρ F : ℝ) : Prop :=
  let p := density g s ρ F
  (∀ x, 0 < p x) ∧ (∫ x, p x) = 1 ∧ ∀ x, DifferentiableAt ℝ p x ∧
    ρ * deriv p x = (g (s * (F + x) / 2) - g (s * (F - x) / 2)) * p x

private theorem Response.stationary (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    Stationary g s ρ F := by
  have hz := hg.mass_pos hs hρ F
  refine ⟨fun r => div_pos (weight_pos g s ρ F r) hz, ?_, fun r => ?_⟩
  · simp only [density, integral_div, div_self hz.ne']
  · have h := (hg.weight_deriv s ρ F r).div_const (∫ x, weight g s ρ F x)
    refine ⟨h.differentiableAt, ?_⟩
    unfold density
    rw [h.deriv]
    unfold gap
    field_simp
    ring

private theorem Response.weight_decay (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    Tendsto (weight g s ρ F) atTop (𝓝 0) := by
  have hd := hg.gap_one hs F
  have h := div_pos hd hρ
  have habs : Tendsto (fun x : ℝ => |x|) atTop atTop :=
    tendsto_atTop_mono (fun x => le_abs_self x) tendsto_id
  have he := Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr h))
  apply squeeze_zero (fun r => (weight_pos g s ρ F r).le) (hg.weight_bound hs hρ hd le_rfl)
  simpa only [Function.comp_def, mul_zero] using (he.const_mul (Real.exp (gap g s F 1 / ρ)))

private theorem Response.integrable_gap (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    Integrable (fun r => gap g s F |r| * weight g s ρ F r) volume := by
  have hc := hg.cont
  exact (hg.integrable hs hρ F).bdd_mul (by unfold gap; fun_prop)
    (ae_of_all _ fun x => hg.gap_bound s F |x|)

-- The integral of the force gap on a half-line is a boundary term, independent of load.
private theorem Response.gap_mass (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    (∫ r, gap g s F |r| * weight g s ρ F r) = 2 * ρ := by
  have hc := hg.cont
  have hint : Integrable (fun r => gap g s F r * weight g s ρ F r) volume :=
    (hg.integrable hs hρ F).bdd_mul (by unfold gap; fun_prop) (ae_of_all _ (hg.gap_bound s F))
  have hd (r : ℝ) (_ : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun x => -ρ * weight g s ρ F x) (gap g s F r * weight g s ρ F r) r := by
    convert (hg.weight_deriv s ρ F r).const_mul (-ρ) using 1
    field_simp
  have hlim := (hg.weight_decay hs hρ F).const_mul (-ρ)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.integrableOn hlim
  have h0 : weight g s ρ F 0 = 1 := by simp [weight]
  have he := integral_comp_abs (f := fun r => gap g s F r * weight g s ρ F r)
  simp only [weight_abs] at he
  rw [he, h, h0]
  ring

private theorem Response.speed_upper (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ) (F : ℝ) :
    (∫ r, pairDrift g s F r * weight g s ρ F r) ≤
      g (s * F / 2) * (∫ r, weight g s ρ F r) + ρ := by
  have ht (r : ℝ) : pairDrift g s F r ≤ g (s * F / 2) + gap g s F |r| / 2 := by
    have h := hg.anti.antitone (show s * F / 2 ≤ s * (F + |r|) / 2 by
      nlinarith [mul_nonneg hs.le (abs_nonneg r)])
    unfold pairDrift gap
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr] at h ⊢
      linarith
    · rw [abs_of_nonpos hr, ← sub_eq_add_neg] at h
      rw [abs_of_nonpos hr, sub_neg_eq_add, ← sub_eq_add_neg]
      linarith
  have h₁ := (hg.integrable hs hρ F).const_mul (g (s * F / 2))
  have h₂ := (hg.integrable_gap hs hρ F).div_const 2
  calc
    _ ≤ ∫ r, g (s * F / 2) * weight g s ρ F r + gap g s F |r| * weight g s ρ F r / 2 := by
      apply integral_mono (hg.numerator_integrable hs hρ F) (h₁.add h₂)
      intro r
      rw [Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (ht r) (weight_pos g s ρ F r).le).trans_eq (by ring)
    _ = _ := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_div, hg.gap_mass hs hρ]
      ring

-- The load can be taken so large that the response varies by arbitrarily little throughout
-- any prescribed interval of separations. Then the normalizing integral is large.
private theorem Response.large_mass (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ)
    {B : ℝ} (hB : 0 < B) :
    ∃ F, 2 ≤ s * F / 2 ∧ B * Real.exp (-1) ≤ ∫ x, weight g s ρ F x := by
  have hb : BddBelow (range g) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (by simpa using hg.bound y)).1
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (range_nonempty g)
    (show sInf (range g) < sInf (range g) + ρ / B from lt_add_of_pos_right _ (div_pos hρ hB))
  let F := 2 * max 2 x / s + B
  have hleft : s * (F - B) / 2 = max 2 x := by
    dsimp [F]
    rw [add_sub_cancel_right]
    field_simp
  have hgap : gap g s F B ≤ ρ / B := by
    unfold gap
    rw [hleft]
    have hy := csInf_le hb (mem_range_self (f := g) (s * (F + B) / 2))
    linarith [hg.anti.antitone (le_max_right 2 x)]
  refine ⟨F, ?_, ?_⟩
  · nlinarith [le_max_left (2 : ℝ) x, mul_pos hs hB]
  have hc := hg.cont
  have hcont : Continuous (gap g s F) := by unfold gap; fun_prop
  have hlow (x : ℝ) (hx : x ∈ Icc 0 B) : Real.exp (-1) ≤ weight g s ρ F x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hx.1
      (hcont.intervalIntegrable _ _) (intervalIntegrable_const (c := ρ / B))
      (fun y hy => ((hg.gap_mono hs F).monotone (hy.2.trans hx.2)).trans hgap)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right hx.2 (div_pos hρ hB).le)
    rw [mul_div_cancel₀ _ hB.ne'] at h'
    change Real.exp (-1) ≤ Real.exp (-(∫ y in (0 : ℝ)..x, gap g s F y) / ρ)
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hρ).mpr (by linarith))
  have hw := hg.integrable hs hρ F
  have h := setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top (μ := volume)).ne)
    hw.integrableOn measurableSet_Icc hlow
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hB.le, sub_zero] at h
  exact h.trans (setIntegral_le_integral hw (ae_of_all _ fun x => (weight_pos g s ρ F x).le))

private theorem Response.eventually_stalls (hg : Response g M) (h1 : g 1 = 0) (hs : 0 < s)
    (hρ : 0 < ρ) : ∃ F, speed g s ρ F < 0 := by
  have h2 := (hg.anti (by norm_num : (1 : ℝ) < 2)).trans_eq h1
  have hd : 0 < -g 2 * Real.exp (-1) := mul_pos (neg_pos.mpr h2) (Real.exp_pos _)
  obtain ⟨B, hB⟩ := exists_gt (ρ / (-g 2 * Real.exp (-1)))
  obtain ⟨F, hF, hmass⟩ := hg.large_mass hs hρ ((div_pos hρ hd).trans hB)
  refine ⟨F, ?_⟩
  rw [speed_eq]
  apply div_neg_of_neg_of_pos _ (hg.mass_pos hs hρ F)
  apply lt_of_le_of_lt (hg.speed_upper hs hρ F)
  have hupper := mul_le_mul_of_nonneg_right (hg.anti.antitone hF) (hg.mass_pos hs hρ F).le
  have hlow := mul_le_mul_of_nonpos_left hmass h2.le
  linarith [(div_lt_iff₀ hd).mp hB]

private theorem Response.zero_load (hg : Response g M) (hs : 0 < s) (hρ : 0 < ρ)
    (h : ∀ x : ℝ, x ≠ 0 → g x + g (-x) < 2 * g 0) : speed g s ρ 0 < g 0 := by
  have hc := hg.cont
  have hp (r : ℝ) (hr : r ≠ 0) : pairDrift g s 0 r < g 0 := by
    simp only [pairDrift, zero_add, zero_sub, mul_neg, neg_div]
    linarith [h (s * r / 2) (div_ne_zero (mul_ne_zero hs.ne' hr) two_ne_zero)]
  have hle (r : ℝ) : pairDrift g s 0 r ≤ g 0 := by
    by_cases hr : r = 0
    · subst r; simp [pairDrift]
    · exact (hp r hr).le
  have h₁ := (hg.integrable hs hρ 0).const_mul (g 0)
  have h₂ := hg.numerator_integrable hs hρ 0
  rw [speed_eq, div_lt_iff₀ (hg.mass_pos hs hρ 0), ← integral_const_mul, ← sub_pos,
    ← integral_sub h₁ h₂]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) ?_ (h₁.sub h₂) ?_ ?_
  · have hw := hg.weight_cont s ρ 0
    unfold pairDrift; fun_prop
  · exact fun r => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hle r) (weight_pos _ _ _ _ _).le)
  · exact (sub_pos.mpr (mul_lt_mul_of_pos_right (hp 1 one_ne_zero) (weight_pos _ _ _ _ _))).ne'

private theorem Response.before_stall (hg : Response g M) (h : Admissible g) (hs : 0 < s)
    (hρ : 0 < ρ) {F : ℝ} (hF : F ≤ 2 / s) : 0 < speed g s ρ F := by
  have hc := hg.cont
  have h1 := h.2.2.2.2.1
  have hf : s * F ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ hs).mp hF
  have hb (r : ℝ) : (g (1 + s * r / 2) + g (1 - s * r / 2)) / 2 ≤ pairDrift g s F r :=
    div_le_div_of_nonneg_right (add_le_add
      (hg.anti.antitone (show s * (F + r) / 2 ≤ 1 + s * r / 2 by linarith))
      (hg.anti.antitone (show s * (F - r) / 2 ≤ 1 - s * r / 2 by linarith))) (by norm_num)
  have hp (r : ℝ) (hr : r ≠ 0) : 0 < pairDrift g s F r := by
    apply lt_of_lt_of_le _ (hb r)
    have hx : s * r / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs.ne' hr) two_ne_zero
    linarith [(reflected h hx).2]
  have hnn (r : ℝ) : 0 ≤ pairDrift g s F r := by
    by_cases hr : r = 0
    · subst r; simpa [h1] using hb 0
    · exact (hp r hr).le
  rw [speed_eq]
  apply div_pos _ (hg.mass_pos hs hρ F)
  have hw := hg.weight_cont s ρ F
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 1) ?_
    (hg.numerator_integrable hs hρ F) (fun r => mul_nonneg (hnn r) (weight_pos _ _ _ _ _).le)
    (mul_pos (hp 1 one_ne_zero) (weight_pos _ _ _ _ _)).ne'
  unfold pairDrift; fun_prop

private theorem single_stall (h : Admissible g) (hs : 0 < s) :
    IsLeast {F : ℝ | g (s * F) ≤ 0} (1 / s) := by
  have h1 := h.2.2.2.2.1
  refine ⟨by simp [hs.ne', h1], ?_⟩
  intro F hF
  rw [div_le_iff₀ hs, mul_comm]
  exact h.2.1.le_iff_ge.mp ((show g (s * F) ≤ 0 from hF).trans_eq h1.symm)

private theorem Response.stall (hg : Response g M) (h : Admissible g) (hs : 0 < s)
    (hρ : 0 < ρ) :
    ∃ F₂, IsLeast {F | speed g s ρ F ≤ 0} F₂ ∧ 2 * (1 / s) < F₂ := by
  let A := {F | speed g s ρ F ≤ 0}
  have hc : IsClosed A := isClosed_le (hg.continuous_speed hs hρ) continuous_const
  obtain ⟨F, hF⟩ := hg.eventually_stalls h.2.2.2.2.1 hs hρ
  have hb (x) (hx : x ∈ A) : 2 / s < x :=
    lt_of_not_ge fun hle => not_lt_of_ge hx (hg.before_stall h hs hρ hle)
  have hm := hc.isLeast_csInf ⟨F, hF.le⟩ ⟨2 / s, fun x hx => (hb x hx).le⟩
  exact ⟨_, hm, by simpa only [← mul_div_assoc, mul_one] using hb _ hm.1⟩

/-- At zero stepping noise the separation equation is deterministic. For an admissible
force–velocity curve, positive stallibility and any fixed load, every solution on the
nonnegative time axis started at zero stays there. At separation zero the pair's velocity
is that of a single motor at half the load. In particular it is one at zero load and its
first nonpositive load is twice the single-motor stall load `1/s`.

This is the deterministic comparison for the model in `two_identical_motors`. -/
theorem no_noise (h : Admissible g) (hs : 0 < s) :
    (∀ (F : ℝ) (r : ℝ → ℝ), r 0 = 0 →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt r
        (g (s * (F + r t) / 2) - g (s * (F - r t) / 2)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), r t = 0) ∧
    (∀ F, pairDrift g s F 0 = g (s * (F / 2))) ∧ pairDrift g s 0 0 = 1 ∧
    IsLeast {F | pairDrift g s F 0 ≤ 0} (2 * (1 / s)) := by
  have he (F : ℝ) : pairDrift g s F 0 = g (s * (F / 2)) := by
    simp [pairDrift, mul_div_assoc]
  refine ⟨?_, he, by simpa [he] using h.2.2.2.1, ?_⟩
  · intro F r hr hd
    have hd' (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivWithinAt r (-gap g s F (r t)) (Ici 0) t := by
      simpa only [gap, neg_sub] using hd t ht
    obtain ⟨M, hb⟩ := h.2.2.1
    have hg : Response g M := ⟨h.1, h.2.1, hb⟩
    have hm := (hg.gap_mono hs F).monotone
    have hz : gap g s F 0 = 0 := by simp [gap]
    have ha : AntitoneOn (fun t => r t * r t) (Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (f' := fun t => -gap g s F (r t) * r t + r t * -gap g s F (r t))
      · exact fun t ht => ((hd' t ht).mul (hd' t ht)).continuousWithinAt
      · intro t ht
        have ht' := hd' t (interior_subset ht)
        exact (ht'.mul ht').mono interior_subset
      · intro t _
        have hp : 0 ≤ gap g s F (r t) * r t := by
          rcases le_total 0 (r t) with ht | ht
          · exact mul_nonneg (hz ▸ hm ht) ht
          · exact mul_nonneg_of_nonpos_of_nonpos (hz ▸ hm ht) ht
        linarith
    intro t ht
    have ht' : r t * r t ≤ r 0 * r 0 := ha self_mem_Ici ht ht
    rw [hr, zero_mul] at ht'
    nlinarith
  · have hm := single_stall h hs
    constructor
    · change pairDrift g s (2 * (1 / s)) 0 ≤ 0
      rw [he, show 2 * (1 / s) / 2 = 1 / s by ring]
      exact hm.1
    · intro F hF
      change pairDrift g s F 0 ≤ 0 at hF
      rw [he] at hF
      linarith [hm.2 (show F / 2 ∈ {u | g (s * u) ≤ 0} from hF)]

/-- **Two identical molecular motors can be slower than one.** Let `s > 0` be the
stallibility and `ρ > 0` the stepping noise. Assume `g` is a bounded continuous strictly
decreasing force–velocity response, `g(0) = 1`, `g(1) = 0`, and, for some `0 < b < 1/2`,
`g'' < 0` on `x ≤ b` and `g'' > 0` on `x ≥ 1−b`. As distance from the center increases on
the positive half-line, the sum at points reflected about zero is nonincreasing and that
about one is nondecreasing.

In the model with the cargo at its conditional mean, the stationary speed of the pair is
strictly below both the single speed and the equal-sharing speed on an open interval about
zero load. The first nonpositive speed occurs at a load strictly greater than twice the
single-motor stall load, in particular for `s < 1`.

For a Gaussian cargo position at fixed motor positions, the load on a single motor has mean
`sF` and variance `s²/2`. With two motors at separation `r`, the means are `s(F±r)/2` and
the variance is `s²/4`. Write `H` for the response averaged with this latter variance and
`G(r) = H(−rs/2)`. Both separation densities are positive, normalized and have zero current
for every load. At zero load the two averaged drifts are `G(−r)` and `G(r)` for signed
separation `r`, with `G` strictly increasing. Their mean for every positive separation,
and the stationary two-motor speed, are strictly less than `G(0)`. The extensions to all
positive `s` for stall and for this Gaussian comparison are derived here. The comparison
is not with the fluctuating single motor, whose variance differs.

Sources:
* Scott A. McKinley, Avanti Athreya, John Fricks, Peter R. Kramer, "Asymptotic analysis of
  microtubule-based transport by multiple identical molecular motors", Journal of Theoretical
  Biology 305 (2012), 54–69, <https://doi.org/10.1016/j.jtbi.2012.03.035>. Published version
  of arXiv:1111.0684, cited next; locators there refer to the arXiv version (not read; unverified).
* S. A. McKinley, A. Athreya, J. Fricks, P. R. Kramer, "Asymptotic Analysis of Microtubule-Based
  Transport by Multiple Identical Molecular Motors", arXiv:1111.0684 (2011), Assumption 1,
  Section 5 (Propositions 5.1–5.2, Lemma 5.3, Theorem 5.4) and the effective drift–diffusion
  limit preceding them. <https://doi.org/10.48550/arXiv.1111.0684> (not read; unverified). -/
theorem two_identical_motors (h : Admissible g) (hs : 0 < s) (hρ : 0 < ρ) :
    let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    let H := gaussianResponse g (v * (1 / 4))
    let G := fun r : ℝ => H (-r * s / 2)
    (∀ F, Stationary g s ρ F ∧ Stationary H s ρ F) ∧
    (∃ c > 0, ∀ F : ℝ, |F| < c → speed g s ρ F < g (s * F) ∧
      speed g s ρ F < g (s * F / 2)) ∧
    IsLeast {F | g (s * F) ≤ 0} (1 / s) ∧
    (∃ F₂, IsLeast {F | speed g s ρ F ≤ 0} F₂ ∧ 2 * (1 / s) < F₂) ∧
    (∀ x F, cargoDrift g s x (x - F) (1 / 2) = gaussianResponse g (v * (1 / 2)) (s * F)) ∧
    (∀ x y F : ℝ, let z := (x + y) / 2 - F / 2
                  let r := x - y
                  cargoDrift g s x z (1 / 4) = H (s * (F + r) / 2) ∧
                  cargoDrift g s y z (1 / 4) = H (s * (F - r) / 2)) ∧
    (∀ x y : ℝ, cargoDrift g s x ((x + y) / 2) (1 / 4) = G (-(x - y)) ∧
      cargoDrift g s y ((x + y) / 2) (1 / 4) = G (x - y)) ∧
    StrictMono G ∧ (∀ r > 0, (G r + G (-r)) / 2 < G 0) ∧
    speed H s ρ 0 < G 0 ∧ G 0 = gaussianResponse g (v * (1 / 4)) 0 := by
  intro v H G
  obtain ⟨M, hb⟩ := h.2.2.1
  have hc := h.1
  have hg : Response g M := ⟨hc, h.2.1, hb⟩
  have hH : Response H M := hg.smooth _
  have hv : 0 < v * (1 / 4) := mul_pos (show 0 < v from NNReal.coe_pos.mp (sq_pos_of_pos hs))
    (by norm_num)
  have hgap (a : ℝ) (ha : a ≠ 0) : H a + H (-a) < 2 * H 0 := hg.gaussian_gap h hv ha
  have hG : G 0 = H 0 := by simp [G]
  have hpair (x y F : ℝ) :
      cargoDrift g s x ((x + y) / 2 - F / 2) (1 / 4) = H (s * (F + (x - y)) / 2) ∧
      cargoDrift g s y ((x + y) / 2 - F / 2) (1 / 4) = H (s * (F - (x - y)) / 2) := by
    simp only [cargo_eq hc, H, v]
    constructor <;> congr 1 <;> ring
  refine ⟨fun F => ⟨hg.stationary hs hρ F, hH.stationary hs hρ F⟩, ?_, single_stall h hs,
    hg.stall h hs hρ, ?_, hpair, ?_, ?_, ?_, ?_, hG⟩
  · have hz := hg.zero_load hs hρ (fun _ hx => (reflected h hx).1)
    have hcont := (hg.continuous_speed hs hρ).continuousAt (x := 0)
    have he₁ := hcont.eventually_lt (g := fun F => g (s * F)) (by fun_prop) (by simpa)
    have he₂ := hcont.eventually_lt (g := fun F => g (s * F / 2)) (by fun_prop) (by simpa)
    obtain ⟨c, hc', hne⟩ := Metric.eventually_nhds_iff.mp (he₁.and he₂)
    exact ⟨c, hc', fun F hF => hne (by simpa [Real.dist_eq] using hF)⟩
  · intro x F
    simp only [cargo_eq hc, v, sub_sub_cancel]
  · intro x y
    convert hpair x y 0 using 1 <;> simp only [G, zero_div, sub_zero, zero_add, zero_sub,
      neg_neg] <;> ring_nf
  · exact fun a b hab => hH.anti (show -b * s / 2 < -a * s / 2 by nlinarith)
  · intro r hr
    have hx : -r * s / 2 ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr.ne') hs.ne')
      two_ne_zero
    have ha := hgap _ hx
    rw [hG]
    dsimp only [G]
    rw [show - -r * s / 2 = -(-r * s / 2) by ring]
    linarith
  · rw [hG]
    exact hH.zero_load hs hρ hgap

end MotorTransport
