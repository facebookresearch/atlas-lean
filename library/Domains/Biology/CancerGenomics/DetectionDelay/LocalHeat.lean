/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HeatDuhamel
public import MathlibExt.Analysis.PDE.HeatKernelBounds
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward heat representation on a rectangle

Differentiate the Gaussian average of the cutoff field at positive lag. A spatial flux
moves the derivatives onto the cutoff and kernel. For continuity at zero lag, integrate
the cutoff correction in the other direction and use the continuous family of heat
solutions on the whole line. This needs no mixed derivative of the field.
-/

open Real Set MeasureTheory Filter Topology
open MathlibExt.Analysis.PDE MathlibExt.Analysis.PDE.HeatKernel

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {t T a b D x : ℝ}

private def held (t a b : ℝ) (g : ℝ → ℝ → ℝ) (s y : ℝ) :=
  g (max t s) (max a (min b y))

private def evolution (D t a b x : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ) :=
  heatSolution (held t a b g s) (D * (s - t)) x

private theorem evolution_continuous (ht : 0 ≤ t) (hT : t ≤ T) (hab : a ≤ b) (D x : ℝ)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (Icc t T ×ˢ Icc a b)) :
    ContinuousOn (evolution D t a b x g) (Icc t T) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (max t p.1, max a (min b p.2)))
      (Icc 0 T ×ˢ univ) (Icc t T ×ˢ Icc a b) := by
    intro p hp
    exact ⟨⟨le_max_left .., max_le hT hp.1.2⟩, le_max_left .., max_le hab (min_le_left ..)⟩
  have hc : ContinuousOn (Function.uncurry (held t a b g)) (Icc 0 T ×ˢ univ) :=
    hg.comp (f := fun p : ℝ × ℝ => (max t p.1, max a (min b p.2)))
      (by fun_prop) hm
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hb : HeatWholeLine.HasExpGrowthOnStrip (held t a b g) T := by
    apply HeatWholeLine.HasExpGrowthOnStrip.of_bounded
    refine ⟨C, fun s hs y => ?_⟩
    exact (Real.norm_eq_abs _).symm.le.trans (hC _ (hm (show (s, y) ∈ Icc 0 T ×ˢ univ from
      ⟨hs, mem_univ _⟩)))
  have hmap : MapsTo (fun s : ℝ => ((s, D * (s - t)), x)) (Icc t T)
      ((Icc 0 T ×ˢ univ) ×ˢ univ) := fun s hs =>
    ⟨⟨⟨ht.trans hs.1, hs.2⟩, mem_univ _⟩, mem_univ _⟩
  exact (heatSolution_family_continuousOn (ht.trans hT) hc hb).comp
    (f := fun s : ℝ => ((s, D * (s - t)), x)) (by fun_prop) hmap

private theorem evolution_zero (D t : ℝ) (hx : x ∈ Icc a b) (g : ℝ → ℝ → ℝ) :
    evolution D t a b x g t = g t x := by
  simp [evolution, held, min_eq_right hx.2, max_eq_right hx.1]

private theorem evolution_pos (hD : 0 < D) (hab : a ≤ b) {s : ℝ} (hs : t < s) (x : ℝ)
    {g : ℝ → ℝ → ℝ} (ha : g s a = 0) (hb : g s b = 0) :
    evolution D t a b x g s = ∫ y in a..b, heatKernel ℝ (D * (s - t)) (x - y) * g s y := by
  rw [evolution, heatSolution_of_pos _ (mul_pos hD (sub_pos.mpr hs)),
    intervalIntegral.integral_of_le hab]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    change heatKernel ℝ (D * (s - t)) (x - y) * held t a b g s y = _
    rw [held, max_eq_right hs.le, min_eq_right hy.2, max_eq_right hy.1.le]
  · intro y hy
    rw [held, max_eq_right hs.le]
    rcases le_or_gt y a with h|h
    · rw [max_eq_left ((min_le_right ..).trans h), ha, mul_zero]
    · have hby : b ≤ y := le_of_not_ge fun h' => hy ⟨h, h'⟩
      rw [min_eq_left hby, max_eq_right hab, hb, mul_zero]

/-- `intervalIntegral.hasDerivWithinAt_integral_on_rectangle` with the parameter first,
at an interior parameter value. -/
private theorem diff_integral {p q s : ℝ} (hab : a ≤ b) (hs : s ∈ Ioo p q)
    {f df : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc p q ×ˢ Icc a b))
    (hc : ContinuousOn (Function.uncurry df) (Icc p q ×ˢ Icc a b))
    (hd : ∀ r ∈ Icc p q, ∀ y ∈ Icc a b, HasDerivAt (fun u => f u y) (df r y) r) :
    HasDerivAt (fun u => ∫ y in a..b, f u y) (∫ y in a..b, df s y) s := by
  have hm : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Icc a b ×ˢ Icc p q) (Icc p q ×ˢ Icc a b) :=
    fun _ h => ⟨h.2, h.1⟩
  exact (intervalIntegral.hasDerivWithinAt_integral_on_rectangle
    (f := fun y s => f s y) (p := fun y s => df s y) hab
    (hf.comp continuous_swap.continuousOn hm) (hc.comp continuous_swap.continuousOn hm)
    (fun y hy r hr => (hd r hr y hy).hasDerivWithinAt) (mem_Icc_of_Ioo hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)

private theorem flux_integral (hab : a ≤ b) {f g v : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (ha : v a = 0) (hb : v b = 0)
    (hd : ∀ y ∈ Ioo a b, HasDerivAt v (f y - g y) y) :
    (∫ y in a..b, f y) = ∫ y in a..b, g y := by
  have hi : IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hf)
  have hj : IntervalIntegrable g volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hg)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hv hd (hi.sub hj)
  simp only [intervalIntegral.integral_sub hi hj, hb, ha, sub_self, sub_eq_zero] at h
  exact h

private def weightedTime (D t x : ℝ) (u v : ℝ → ℝ → ℝ) (s y : ℝ) :=
  D * heatKernelDxx (D * (s - t)) (x - y) * u s y + heatKernel ℝ (D * (s - t)) (x - y) * v s y

private theorem kernel_cont {p q : ℝ} (hD : 0 < D) (hp : t < p) (x a b : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => heatKernel ℝ (D * (z.1 - t)) (x - z.2))
      (Icc p q ×ˢ Icc a b) ∧
    ContinuousOn (fun z : ℝ × ℝ => heatKernelDxx (D * (z.1 - t)) (x - z.2))
      (Icc p q ×ˢ Icc a b) := by
  let S := Icc p q ×ˢ Icc a b
  have ht (z : ℝ × ℝ) (hz : z ∈ S) : 0 < D * (z.1 - t) :=
    mul_pos hD (sub_pos.mpr (hp.trans_le hz.1.1))
  have htime : ContinuousOn (fun z : ℝ × ℝ => D * (z.1 - t)) S := by fun_prop
  have hspace : ContinuousOn (fun z : ℝ × ℝ => x - z.2) S := by fun_prop
  have hden := htime.const_mul 4
  have hnonzero (z) (hz : z ∈ S) : 4 * (D * (z.1 - t)) ≠ 0 :=
    (mul_pos (by norm_num) (ht z hz)).ne'
  have hc : ContinuousOn (fun z : ℝ × ℝ => heatKernel ℝ (D * (z.1 - t)) (x - z.2)) S := by
    simp_rw [heatKernel_real]
    exact ((htime.const_mul (4 * Real.pi)).rpow_const (fun z hz =>
      Or.inl (mul_pos (by positivity) (ht z hz)).ne')).mul
      (((hspace.pow 2).neg.div hden hnonzero).rexp)
  refine ⟨hc, ?_⟩
  have hu := (hspace.pow 2).div ((htime.pow 2).const_mul 4)
    (fun z hz => (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos (ht z hz) 2)).ne')
  have hv := (continuousOn_const (c := (1 : ℝ))).div (htime.const_mul 2)
    (fun z hz => (mul_pos (by norm_num : (0 : ℝ) < 2) (ht z hz)).ne')
  exact (hu.sub hv).mul hc

private theorem evolution_deriv (hD : 0 < D) (hab : a ≤ b) {s : ℝ} (hs : s ∈ Ioo t T)
    {u v : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc t T ×ˢ Icc a b))
    (hv : ContinuousOn (Function.uncurry v) (Icc t T ×ˢ Icc a b))
    (hz : ∀ r ∈ Icc t T, u r a = 0 ∧ u r b = 0)
    (hd : ∀ r ∈ Ioo t T, ∀ y ∈ Icc a b, HasDerivAt (fun p => u p y) (v r y) r) (x : ℝ) :
    HasDerivAt (evolution D t a b x u) (∫ y in a..b, weightedTime D t x u v s y) s := by
  obtain ⟨p, htp, hps⟩ := exists_between hs.1
  obtain ⟨q, hsq, hqT⟩ := exists_between hs.2
  have hr {r} (hr : r ∈ Icc p q) : r ∈ Ioo t T := ⟨htp.trans_le hr.1, hr.2.trans_lt hqT⟩
  have sub : Icc p q ×ˢ Icc a b ⊆ Icc t T ×ˢ Icc a b :=
    fun _ h => ⟨mem_Icc_of_Ioo (hr h.1), h.2⟩
  obtain ⟨hk, hkk⟩ := kernel_cont (q := q) hD htp x a b
  let f := fun r y => heatKernel ℝ (D * (r - t)) (x - y) * u r y
  have hfc : ContinuousOn (Function.uncurry f) (Icc p q ×ˢ Icc a b) := hk.mul (hu.mono sub)
  have hdc : ContinuousOn (Function.uncurry (weightedTime D t x u v)) (Icc p q ×ˢ Icc a b) :=
    ((continuousOn_const.mul hkk).mul (hu.mono sub)).add (hk.mul (hv.mono sub))
  have hfd (r : ℝ) (hr' : r ∈ Icc p q) (y : ℝ) (hy : y ∈ Icc a b) :
      HasDerivAt (fun s => f s y) (weightedTime D t x u v r y) r := by
    have hkr := (hasDerivAt_heatKernel_time_dxx
      (mul_pos hD (sub_pos.mpr (hr hr').1)) (x - y)).comp r
        (((hasDerivAt_id' r).sub_const t).const_mul D)
    convert hkr.mul (hd r (hr hr') y hy) using 1
    · rfl
    · unfold weightedTime; simp only [Function.comp_apply]; ring
  apply (diff_integral hab (show s ∈ Ioo p q from ⟨hps, hsq⟩) hfc hdc hfd).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr'
  obtain ⟨ha, hb⟩ := hz r (mem_Icc_of_Ioo hr')
  exact evolution_pos hD hab hr'.1 x ha hb

private def forcing (D : ℝ) (χ χ' χ'' : ℝ → ℝ) (w wy H : ℝ → ℝ → ℝ) (s y : ℝ) :=
  χ y * H s y - D * (2 * χ' y * wy s y + χ'' y * w s y)

private def correction (D t x : ℝ) (χ χ' χ'' : ℝ → ℝ) (w H : ℝ → ℝ → ℝ) (s y : ℝ) :=
  let k := D * (s - t)
  heatKernel ℝ k (x - y) * χ y * H s y +
    D * (-2 * heatKernelDx k (x - y) * χ' y + heatKernel ℝ k (x - y) * χ'' y) * w s y

variable {χ χ' χ'' : ℝ → ℝ} {w wt wy wyy H : ℝ → ℝ → ℝ}

private theorem spatial_flux (hD : 0 < D) (hab : a ≤ b) {s : ℝ} (hs : t < s) (x : ℝ)
    (hc : ContinuousOn χ (Icc a b)) (hc' : ContinuousOn χ' (Icc a b))
    (hc'' : ContinuousOn χ'' (Icc a b)) (ha : χ a = 0 ∧ χ' a = 0) (hb : χ b = 0 ∧ χ' b = 0)
    (hw : ContinuousOn (w s) (Icc a b)) (hwt : ContinuousOn (wt s) (Icc a b))
    (hwy : ContinuousOn (wy s) (Icc a b)) (hH : ContinuousOn (H s) (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt χ (χ' y) y ∧ HasDerivAt χ' (χ'' y) y ∧
      HasDerivAt (w s) (wy s y) y ∧ HasDerivAt (wy s) (wyy s y) y ∧
      wt s y + D * wyy s y = -H s y) :
    (∫ y in a..b, weightedTime D t x (fun s y => χ y * w s y) (fun s y => χ y * wt s y) s y) =
      -(∫ y in a..b, correction D t x χ χ' χ'' w H s y) := by
  let k := D * (s - t)
  have hk : 0 < k := mul_pos hD (sub_pos.mpr hs)
  let K := fun y => heatKernel ℝ k (x - y)
  let X := fun y => heatKernelDx k (x - y)
  let U := fun y => K y * χ y
  let V := fun y => K y * χ' y - X y * χ y
  have hK : ContinuousOn K (Icc a b) :=
    ((heatKernel_contDiff k).continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have hX : ContinuousOn X (Icc a b) :=
    ((heatKernelDx_continuous k).comp (continuous_const.sub continuous_id)).continuousOn
  have hY : ContinuousOn (fun y => heatKernelDxx k (x - y)) (Icc a b) :=
    ((heatKernelDxx_continuous k).comp (continuous_const.sub continuous_id)).continuousOn
  rw [← intervalIntegral.integral_neg]
  refine flux_integral hab ?_ ?_ (v := fun y => D * (V y * w s y - U y * wy s y)) ?_ ?_ ?_ ?_
  · exact ((continuousOn_const.mul hY).mul (hc.mul hw)).add (hK.mul (hc.mul hwt))
  · exact (((hK.mul hc).mul hH).add ((continuousOn_const.mul
      (((continuousOn_const.mul hX).mul hc').add (hK.mul hc''))).mul hw)).neg
  · exact continuousOn_const.mul ((((hK.mul hc').sub (hX.mul hc)).mul hw).sub
      ((hK.mul hc).mul hwy))
  · simp [V, U, ha.1, ha.2]
  · simp [V, U, hb.1, hb.2]
  intro y hy
  obtain ⟨dc, dc', dw, dy, eq⟩ := hd y hy
  have hy' := (hasDerivAt_const y x).sub (hasDerivAt_id' y)
  have dK := (hasDerivAt_heatKernel_space k (x - y)).comp y hy'
  have dX := (hasDerivAt_heatKernelDx_space hk (x - y)).comp y hy'
  have dV := (dK.mul dc').sub (dX.mul dc)
  convert ((dV.mul dw).sub ((dK.mul dc).mul dy)).const_mul D using 1
  · rfl
  · simp only [weightedTime, correction, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, k]
    rw [show wt s y = -H s y - D * wyy s y from eq_sub_of_add_eq eq]
    ring

private theorem integrated_correction (D t : ℝ) (hab : a ≤ b) {s : ℝ} (x : ℝ)
    (hc : ContinuousOn χ (Icc a b)) (hc' : ContinuousOn χ' (Icc a b))
    (hc'' : ContinuousOn χ'' (Icc a b)) (ha : χ' a = 0) (hb : χ' b = 0)
    (hw : ContinuousOn (w s) (Icc a b)) (hwy : ContinuousOn (wy s) (Icc a b))
    (hH : ContinuousOn (H s) (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt χ' (χ'' y) y ∧ HasDerivAt (w s) (wy s y) y) :
    (∫ y in a..b, correction D t x χ χ' χ'' w H s y) =
      ∫ y in a..b, heatKernel ℝ (D * (s - t)) (x - y) * forcing D χ χ' χ'' w wy H s y := by
  let k := D * (s - t)
  let K := fun y => heatKernel ℝ k (x - y)
  have hK : ContinuousOn K (Icc a b) :=
    ((heatKernel_contDiff k).continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have hX : ContinuousOn (fun y => heatKernelDx k (x - y)) (Icc a b) :=
    ((heatKernelDx_continuous k).comp (continuous_const.sub continuous_id)).continuousOn
  refine flux_integral hab ?_ ?_ (v := fun y => 2 * D * (K y * χ' y * w s y)) ?_ ?_ ?_ ?_
  · exact ((hK.mul hc).mul hH).add ((continuousOn_const.mul
      (((continuousOn_const.mul hX).mul hc').add (hK.mul hc''))).mul hw)
  · exact hK.mul ((hc.mul hH).sub (continuousOn_const.mul
      (((continuousOn_const.mul hc').mul hwy).add (hc''.mul hw))))
  · exact continuousOn_const.mul ((hK.mul hc').mul hw)
  · simp [ha]
  · simp [hb]
  intro y hy
  obtain ⟨dc, dw⟩ := hd y hy
  have dK := (hasDerivAt_heatKernel_space k (x - y)).comp y
    ((hasDerivAt_const y x).sub (hasDerivAt_id' y))
  convert ((dK.mul dc).mul dw).const_mul (2 * D) using 1
  · rfl
  · simp only [correction, forcing, Pi.mul_apply, Function.comp_apply, k]
    ring

/-- Backward Gaussian representation on `[t,T] × [a,b]`, allowing `t = 0`. Let `D > 0`,
`0 ≤ t < T`, and `x ∈ [a,b]`. Assume continuity of the field, the source, and the two
first partial derivatives on the closed rectangle, with the equation `wₜ + D wᵧᵧ = -H`
in its interior. The time derivative is needed only at interior times; spatial derivatives
are needed at interior points of the spatial interval, including on the terminal slice.
For a cutoff equal to one at `x` with its first two derivatives continuous and all three
vanishing at the spatial endpoints, `w t x` is the terminal Gaussian average plus the
integrated source and cutoff terms below. The minus sign on `heatKernelDx` comes from
differentiating in the integration variable. -/
theorem local_heat (hD : 0 < D) (ht : 0 ≤ t) (hT : t < T) (hx : x ∈ Icc a b)
    (hc : ContinuousOn χ (Icc a b)) (hc' : ContinuousOn χ' (Icc a b))
    (hc'' : ContinuousOn χ'' (Icc a b)) (hx' : χ x = 1)
    (ha : χ a = 0 ∧ χ' a = 0 ∧ χ'' a = 0) (hb : χ b = 0 ∧ χ' b = 0 ∧ χ'' b = 0)
    (dc : ∀ y ∈ Ioo a b, HasDerivAt χ (χ' y) y ∧ HasDerivAt χ' (χ'' y) y)
    (hw : ContinuousOn (Function.uncurry w) (Icc t T ×ˢ Icc a b))
    (hwt : ContinuousOn (Function.uncurry wt) (Icc t T ×ˢ Icc a b))
    (hwy : ContinuousOn (Function.uncurry wy) (Icc t T ×ˢ Icc a b))
    (hH : ContinuousOn (Function.uncurry H) (Icc t T ×ˢ Icc a b))
    (dt : ∀ s ∈ Ioo t T, ∀ y ∈ Icc a b, HasDerivAt (fun r => w r y) (wt s y) s)
    (dy : ∀ s ∈ Icc t T, ∀ y ∈ Ioo a b,
      HasDerivAt (w s) (wy s y) y ∧ HasDerivAt (wy s) (wyy s y) y)
    (eq : ∀ s ∈ Ioo t T, ∀ y ∈ Ioo a b, wt s y + D * wyy s y = -H s y) :
    w t x = (∫ y in a..b, heatKernel ℝ (D * (T - t)) (x - y) * (χ y * w T y)) +
      ∫ s in t..T, ∫ y in a..b,
        heatKernel ℝ (D * (s - t)) (x - y) * χ y * H s y +
        D * (-2 * heatKernelDx (D * (s - t)) (x - y) * χ' y +
          heatKernel ℝ (D * (s - t)) (x - y) * χ'' y) * w s y := by
  have hab := hx.1.trans hx.2
  let U := fun s y => χ y * w s y
  let V := forcing D χ χ' χ'' w wy H
  let F := evolution D t a b x U
  let G := evolution D t a b x V
  let R := Icc t T ×ˢ Icc a b
  have lift {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
      ContinuousOn (fun z : ℝ × ℝ => g z.2) R :=
    hg.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hu : ContinuousOn (Function.uncurry U) R := (lift hc).mul hw
  have hv : ContinuousOn (Function.uncurry V) R := ((lift hc).mul hH).sub
    (continuousOn_const.mul
      (((continuousOn_const.mul (lift hc')).mul hwy).add ((lift hc'').mul hw)))
  have hz (s) (_hs : s ∈ Icc t T) : U s a = 0 ∧ U s b = 0 := by simp [U, ha.1, hb.1]
  have hi : ContinuousOn F (Icc t T) := evolution_continuous ht hT.le hab D x hu
  have hj : ContinuousOn G (Icc t T) := evolution_continuous ht hT.le hab D x hv
  have hG (s : ℝ) (hs : s ∈ Ioc t T) : G s = ∫ y in a..b, correction D t x χ χ' χ'' w H s y := by
    have hs' := Ioc_subset_Icc_self hs
    have h₀ : V s a = 0 := by simp [V, forcing, ha.1, ha.2.1, ha.2.2]
    have h₁ : V s b = 0 := by simp [V, forcing, hb.1, hb.2.1, hb.2.2]
    rw [show G s = _ from evolution_pos hD hab hs.1 x h₀ h₁]
    exact (integrated_correction D t hab x hc hc' hc'' ha.2.1 hb.2.1
      (hw.uncurry_left _ hs') (hwy.uncurry_left _ hs') (hH.uncurry_left _ hs')
      (fun y hy => ⟨(dc y hy).2, (dy s hs' y hy).1⟩)).symm
  have hd (s : ℝ) (hs : s ∈ Ioo t T) : HasDerivAt F (-G s) s := by
    have hs' := mem_Icc_of_Ioo hs
    have hflux := spatial_flux (wyy := wyy) hD hab hs.1 x hc hc' hc'' ⟨ha.1, ha.2.1⟩
      ⟨hb.1, hb.2.1⟩ (hw.uncurry_left _ hs') (hwt.uncurry_left _ hs')
      (hwy.uncurry_left _ hs') (hH.uncurry_left _ hs') (fun y hy =>
        ⟨(dc y hy).1, (dc y hy).2, (dy s hs' y hy).1, (dy s hs' y hy).2, eq s hs y hy⟩)
    rw [hG s ⟨hs.1, hs.2.le⟩, ← hflux]
    exact evolution_deriv (v := fun r y => χ y * wt r y) hD hab hs hu ((lift hc).mul hwt)
      hz (fun r hr y hy => (dt r hr y hy).const_mul _) x
  have hint : IntervalIntegrable (fun s => -G s) volume t T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact hj.neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hi hd hint
  have hft : F t = w t x := by rw [show F t = _ from evolution_zero D t hx U]; simp [U, hx']
  have hfT := evolution_pos hD hab hT x (hz T ⟨hT.le, le_rfl⟩).1 (hz T ⟨hT.le, le_rfl⟩).2
  rw [intervalIntegral.integral_neg, hft, show F T = _ from hfT] at h
  have hh : (∫ s in t..T, G s) = ∫ s in t..T, ∫ y in a..b, correction D t x χ χ' χ'' w H s y := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => hG s hs)
  rw [hh] at h
  change w t x = (∫ y in a..b, heatKernel ℝ (D * (T - t)) (x - y) * U T y) +
    ∫ s in t..T, ∫ y in a..b, correction D t x χ χ' χ'' w H s y
  linarith only [h]

end

end Domains.Biology.CancerGenomics.DetectionDelay
