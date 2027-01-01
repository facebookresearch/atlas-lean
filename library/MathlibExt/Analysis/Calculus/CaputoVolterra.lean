/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.CaputoDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Generalized Volterra estimate for Caputo derivatives

Truncating the singular weight and applying the second mean value theorem avoids
assuming continuity of the derivative of the path.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MetaMathlibExt

/-- For a real function `g` and reference value `b`, the generalized Volterra potential at `z`
is `z - b - ∫ s in b..z, g b / g s`, with an oriented interval integral. Its application
below uses positive `b,z` and a positive continuous monotone (non-decreasing) `g` on `(0,∞)`.

Sources: Boukhouima, Hattaf, Lotfi, Mahrouf, Torres and Yousfi, *Lyapunov functions for
fractional-order systems in biology*, equation (3), https://doi.org/10.1016/j.chaos.2020.110224. -/
def volterraPotential (g : ℝ → ℝ) (b z : ℝ) : ℝ :=
  z - b - ∫ s in b..z, g b / g s

private theorem potential_deriv {g : ℝ → ℝ} {b z : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hg : ContinuousOn g (Ioi 0)) (hp : ∀ s ∈ Ioi 0, g s ≠ 0) :
    HasDerivAt (volterraPotential g b) (1 - g b / g z) z := by
  have hc : ContinuousOn (fun s => g b / g s) (Ioi 0) :=
    continuousOn_const.div hg hp
  have hs : [[b, z]] ⊆ Ioi (0 : ℝ) := fun _ h => lt_of_lt_of_le (lt_min hb hz) h.1
  have hi := intervalIntegral.integral_hasDerivAt_right ((hc.mono hs).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi z hz) (hc.continuousAt (Ioi_mem_nhds hz))
  exact ((hasDerivAt_id z).sub_const b).sub hi

private theorem potential_support {g : ℝ → ℝ} {b z u : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hu : 0 < u) (hg : ContinuousOn g (Ioi 0)) (hp : ∀ s ∈ Ioi 0, 0 < g s)
    (hm : MonotoneOn g (Ioi 0)) :
    (1 - g b / g z) * (u - z) ≤ volterraPotential g b u - volterraPotential g b z := by
  let D := fun s => 1 - g b / g s
  have hD : MonotoneOn D (Ioi 0) := fun v hv w hw hvw =>
    sub_le_sub_left (div_le_div_of_nonneg_left (hp b hb).le (hp v hv) (hm hv hw hvw)) 1
  have hd s (hs : 0 < s) := potential_deriv hb hs hg (fun s hs => (hp s hs).ne')
  have aux {v w : ℝ} (hv : 0 < v) (hvw : v < w) :
      ∃ c ∈ Ioo v w, volterraPotential g b w - volterraPotential g b v = D c * (w - v) := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (volterraPotential g b) D hvw
      (fun s hs => (hd s (hv.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hv.trans hs.1))
    exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr hvw.ne')).mp he).symm⟩
  change D z * _ ≤ _
  rcases lt_trichotomy z u with h | rfl | h
  · obtain ⟨c, hc, he⟩ := aux hz h
    rw [he]
    exact mul_le_mul_of_nonneg_right (hD hz (hz.trans hc.1) hc.1.le) (sub_nonneg.mpr h.le)
  · simp
  · obtain ⟨c, hc, he⟩ := aux hu h
    have hh := mul_le_mul_of_nonneg_right (hD (hu.trans hc.1) hz hc.2.le) (sub_nonneg.mpr h.le)
    linarith only [he, hh]

private theorem weighted_nonneg_of_tails {a b : ℝ} {w f : ℝ → ℝ} (hab : a ≤ b)
    (hw : MonotoneOn w (Ico a b)) (ha : 0 ≤ w a)
    (hf : IntervalIntegrable f volume a b)
    (hF : ∀ c ∈ Icc a b, 0 ≤ ∫ s in c..b, f s) : 0 ≤ ∫ s in a..b, w s * f s := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  by_cases hI : IntervalIntegrable (fun s => w s * f s) volume a b
  swap
  · rw [intervalIntegral.integral_undef hI]
  let W (n : ℕ) (s : ℝ) : ℝ := if s < b then min (w s) n else n
  have hW n : MonotoneOn (W n) (Icc a b) := by
    intro x hx y hy hxy
    by_cases h : y < b
    · simp only [W, ite_eq_left h, ite_eq_left (hxy.trans_lt h)]
      exact min_le_min_right _ (hw ⟨hx.1, hxy.trans_lt h⟩ ⟨hy.1, h⟩ hxy)
    · simp only [W, ite_eq_right h]
      split_ifs <;> simp
  have hpos n : 0 ≤ ∫ s in a..b, W n s * f s := by
    have h₀ : 0 ≤ W n a := by simp [W, hab, ha]
    obtain ⟨c, hc, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      hab.le h₀ (hW n) hf
    rw [he]
    exact mul_nonneg (h₀.trans (hW n ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)) (hF c hc)
  refine le_of_tendsto_of_tendsto' (b := atTop (α := ℕ)) tendsto_const_nhds ?_ hpos
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖w s * f s‖)
  · apply Eventually.of_forall
    intro n
    have hM : AEMeasurable (W n) (volume.restrict (Ι a b)) := by
      rw [uIoc_of_le hab.le]
      exact (aemeasurable_restrict_of_monotoneOn measurableSet_Icc (hW n)).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact hM.aestronglyMeasurable.mul hf.def'.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    filter_upwards [Measure.ae_ne volume b] with s hne hs
    rw [uIoc_of_le hab.le] at hs
    have hsb := lt_of_le_of_ne hs.2 hne
    have hw₀ := ha.trans (hw ⟨le_rfl, hab⟩ ⟨hs.1.le, hsb⟩ hs.1.le)
    simp only [W, ite_eq_left hsb, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_min hw₀ (Nat.cast_nonneg n)), abs_of_nonneg hw₀]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (abs_nonneg _)
  · exact hI.norm
  · filter_upwards [Measure.ae_ne volume b] with s hne hs
    rw [uIoc_of_le hab.le] at hs
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (w s)] with n hn
    simp [W, lt_of_le_of_ne hs.2 hne, min_eq_left hn]

private theorem unweight {u t : ℝ} {f : ℝ → ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hi : IntervalIntegrable (fun s => (t - s) ^ (-u) * f s) volume 0 t) :
    IntervalIntegrable f volume 0 t := by
  have hc : Continuous (fun s : ℝ => (t - s) ^ u) :=
    (Real.continuous_rpow_const hu).comp (continuous_const.sub continuous_id)
  apply (hi.continuousOn_mul hc.continuousOn).congr_uIoo
  rw [uIoo_of_le ht]
  intro s hs
  dsimp
  rw [Real.rpow_neg (sub_nonneg.mpr hs.2.le), ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne', one_mul]

/-- If `0 ≤ u`, `0 ≤ t`, `F` is continuous on `[0,t]`, has derivative `f` on `(0,t)`, the
weighted integrand `(t-s)^(-u) f(s)` is integrable, and `F` attains its maximum at `t`, its
weighted integral is at least `t^(-u) (F(t)-F(0))`. No upper bound on `u` is needed if the
integral exists. The case `0 < u`, `0 < t` is the one used for Caputo derivatives; at `t = 0`
both sides vanish.

Sources: derived here using the second mean value theorem for integrals; compare the boundary
term in Boukhouima et al., equation (11), https://doi.org/10.1016/j.chaos.2020.110224. -/
theorem caputoKernel_integral_ge_of_max {u t : ℝ} {F f : ℝ → ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hc : ContinuousOn F (Icc 0 t)) (hd : ∀ s ∈ Ioo 0 t, HasDerivAt F (f s) s)
    (hi : IntervalIntegrable (fun s => (t - s) ^ (-u) * f s) volume 0 t)
    (hmax : ∀ s ∈ Icc 0 t, F s ≤ F t) :
    t ^ (-u) * (F t - F 0) ≤ ∫ s in (0 : ℝ)..t, (t - s) ^ (-u) * f s := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let k := fun s : ℝ => (t - s) ^ (-u)
  let w := fun s => k s - t ^ (-u)
  have hf := unweight hu ht.le hi
  have hdiff : IntervalIntegrable (fun s => t ^ (-u) * f s) volume 0 t := hf.const_mul _
  have he s : w s * f s = k s * f s - t ^ (-u) * f s := sub_mul ..
  have h := weighted_nonneg_of_tails (w := w) ht.le (fun x _ y hy hxy =>
    sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2)
      (sub_le_sub_left hxy t) (neg_nonpos.mpr hu)) _) (by simp [w, k])
    hf (fun c hc' => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc'.2
        (hc.mono (Icc_subset_Icc_left hc'.1))
        (fun s hs => hd s ⟨hc'.1.trans_lt hs.1, hs.2⟩)
        (hf.mono_set (by rw [uIcc_of_le ht.le]; exact uIcc_subset_Icc hc' ⟨ht.le, le_rfl⟩))]
      exact sub_nonneg.mpr (hmax c hc'))
  simp only [he] at h
  rw [intervalIntegral.integral_sub hi hdiff, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc hd hf] at h
  exact sub_nonneg.mp h

/-- Suppose `b > 0`, `g` is positive, continuous and monotone (non-decreasing) on `(0,∞)`, and
the positive path `x` is continuous on `[0,t]` and has Caputo derivative `v` of order `u` there
(lower terminal zero, `t > 0`, `0 < u ≤ 1`). Then the Caputo derivative of `volterraPotential g b`
composed with `x` exists and is at most `(1 - g b / g (x t)) * v`. In fractional order the input
Caputo derivative includes integrability of the weighted ordinary derivative; no continuous
derivative of `x` is assumed. At order one this is the ordinary chain rule.

Sources: Boukhouima, Hattaf, Lotfi, Mahrouf, Torres and Yousfi, *Lyapunov functions for
fractional-order systems in biology*, Lemma 2.1, equation (8),
https://doi.org/10.1016/j.chaos.2020.110224. The paper assumes `g` is differentiable and
strictly increasing; that lemma is the special case of this one, which needs only continuity
and monotonicity. The input Caputo integral is required to exist as a Lebesgue integral. -/
theorem HasCaputoDerivAt.volterra {g x : ℝ → ℝ} {u t v b : ℝ} (hx : HasCaputoDerivAt u x v t)
    (hb : 0 < b) (hg : ContinuousOn g (Ioi 0)) (hp : ∀ s ∈ Ioi 0, 0 < g s)
    (hm : MonotoneOn g (Ioi 0)) (hc : ContinuousOn x (Icc 0 t))
    (hxpos : ∀ s ∈ Icc 0 t, 0 < x s) :
    ∃ q, HasCaputoDerivAt u (fun s => volterraPotential g b (x s)) q t ∧
      q ≤ (1 - g b / g (x t)) * v := by
  obtain ⟨ht, hx⟩ := hx
  let P := volterraPotential g b
  let D := fun s => 1 - g b / g (x s)
  have hPd s hs := potential_deriv hb (hxpos s hs) hg (fun s hs => (hp s hs).ne')
  have ht' : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  by_cases h1 : u = 1
  · rw [ite_eq_left h1] at hx
    refine ⟨D t * v, ⟨ht, ?_⟩, le_rfl⟩
    rw [ite_eq_left h1]
    exact (hPd t ht').comp t hx
  rw [ite_eq_right h1] at hx
  obtain ⟨hu, hu', hxd, hi, rfl⟩ := hx
  let y := fun s => P (x s)
  let k := fun s => (t - s) ^ (-u)
  have hy s (hs : s ∈ Ioo 0 t) : HasDerivAt y (D s * deriv x s) s :=
    (hPd s (mem_Icc_of_Ioo hs)).comp s
      ((hxd s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  have hDc : ContinuousOn D (Icc 0 t) := continuousOn_const.sub
    (continuousOn_const.div (hg.comp hc hxpos) (fun s hs => (hp _ (hxpos s hs)).ne'))
  have hyc : ContinuousOn y (Icc 0 t) := fun s hs =>
    (hPd s hs).continuousAt.comp_continuousWithinAt (hc s hs)
  have hyi : IntervalIntegrable (fun s => k s * deriv y s) volume 0 t := by
    apply (hi.continuousOn_mul (uIcc_of_le ht.le ▸ hDc)).congr_uIoo
    rw [uIoo_of_le ht.le]
    intro s hs
    change D s * (k s * deriv x s) = k s * deriv y s
    rw [(hy s hs).deriv]
    ring
  refine ⟨(1 / Real.Gamma (1 - u)) * (∫ s in (0 : ℝ)..t, k s * deriv y s), ⟨ht, ?_⟩, ?_⟩
  · rw [ite_eq_right h1]
    exact ⟨hu, hu', fun s hs => (hy s hs).differentiableAt.differentiableWithinAt, hyi, rfl⟩
  let F := fun s => D t * x s - y s
  let f := fun s => D t * deriv x s - deriv y s
  have hF s (hs : s ∈ Icc 0 t) : F s ≤ F t := by
    have h := potential_support hb (hxpos t ht') (hxpos s hs) hg hp hm
    dsimp [F, y, P, D]
    linarith only [h]
  have hdiff : IntervalIntegrable (fun s => D t * (k s * deriv x s)) volume 0 t := hi.const_mul _
  have he s : k s * f s = D t * (k s * deriv x s) - k s * deriv y s := by dsimp [f]; ring
  have hfi : IntervalIntegrable (fun s => k s * f s) volume 0 t := by
    simpa only [he] using hdiff.sub hyi
  have hh := caputoKernel_integral_ge_of_max hu.le ht.le
    ((continuousOn_const.mul hc).sub hyc : ContinuousOn F _)
    (fun s hs => (((hxd s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt.const_mul
      (D t)).sub (hy s hs).differentiableAt.hasDerivAt) hfi hF
  have hn : 0 ≤ ∫ s in (0 : ℝ)..t, k s * f s :=
    (mul_nonneg (Real.rpow_nonneg ht.le _) (sub_nonneg.mpr (hF 0 ⟨le_rfl, ht.le⟩))).trans hh
  simp only [he] at hn
  rw [intervalIntegral.integral_sub hdiff hyi, intervalIntegral.integral_const_mul] at hn
  have hpref := one_div_nonneg.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hu')).le
  change (1 / Real.Gamma (1 - u)) * _ ≤ D t * ((1 / Real.Gamma (1 - u)) * _)
  rw [mul_left_comm (D t)]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hn) hpref

/-- The Caputo derivative with real lower terminal `a`, evaluated at time `t`: for `a < t`
use the zero-terminal derivative of the translated path `s ↦ x (a+s)` at elapsed time `t-a`.
At `a=t` take the ordinary derivative for order one and the empty integral (zero) for orders
strictly between zero and one. No value is admitted for `t<a` or orders outside `(0,1]`.

Sources: Boukhouima et al., equation (6) and Lemma 2.1,
https://doi.org/10.1016/j.chaos.2020.110224. -/
def HasCaputoDerivFromAt (u a : ℝ) (x : ℝ → ℝ) (v t : ℝ) : Prop :=
  if a = t then if u = 1 then HasDerivAt x v t else 0 < u ∧ u < 1 ∧ v = 0
  else HasCaputoDerivAt u (fun s => x (a + s)) v (t - a)

/-- Suppose `b > 0`, `g` is positive, continuous and monotone (non-decreasing) on `(0,∞)`, and
`x` is positive and continuous on `[a,t]` and has Caputo derivative `v` there, of order `0 < u ≤ 1`
with lower terminal `a ≤ t`. The Caputo derivative `q` of the generalized Volterra potential
along `x` exists and `q ≤ (1 - g(b)/g(x(t))) v`. At the initial instant of a fractional order,
both derivatives vanish; at order one the chain rule gives equality.

Sources: Boukhouima et al., Lemma 2.1, equation (8), https://doi.org/10.1016/j.chaos.2020.110224,
with existence of the input Lebesgue integral made explicit. The paper assumes `g` is
differentiable and strictly increasing; that lemma is the special case of this one, which needs
only continuity, positivity and monotonicity. -/
theorem HasCaputoDerivFromAt.volterra {g x : ℝ → ℝ} {u a t v b : ℝ}
    (hx : HasCaputoDerivFromAt u a x v t) (hb : 0 < b) (hg : ContinuousOn g (Ioi 0))
    (hp : ∀ s ∈ Ioi 0, 0 < g s) (hm : MonotoneOn g (Ioi 0))
    (hc : ContinuousOn x (Icc a t)) (hxpos : ∀ s ∈ Icc a t, 0 < x s) :
    ∃ q, HasCaputoDerivFromAt u a (fun s => volterraPotential g b (x s)) q t ∧
      q ≤ (1 - g b / g (x t)) * v := by
  unfold HasCaputoDerivFromAt at hx ⊢
  by_cases hat : a = t
  · subst a
    simp only at hx ⊢
    by_cases h1 : u = 1
    · rw [ite_eq_left h1] at hx
      refine ⟨_, ?_, le_rfl⟩
      rw [ite_eq_left h1]
      exact (potential_deriv hb (hxpos t ⟨le_rfl, le_rfl⟩) hg
        (fun s hs => (hp s hs).ne')).comp t hx
    · rw [ite_eq_right h1] at hx
      refine ⟨0, ?_, by simp [hx.2.2]⟩
      rw [ite_eq_right h1]
      exact ⟨hx.1, hx.2.1, rfl⟩
  · rw [ite_eq_right hat] at hx
    have hmap : MapsTo (fun s : ℝ => a + s) (Icc 0 (t - a)) (Icc a t) := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨q, hq, hle⟩ := hx.volterra hb hg hp hm
      (hc.comp (continuous_const.add continuous_id).continuousOn hmap)
      (fun s hs => hxpos _ (hmap hs))
    refine ⟨q, ?_, ?_⟩
    · rw [ite_eq_right hat]
      exact hq
    · simpa only [add_sub_cancel] using hle

end MetaMathlibExt
