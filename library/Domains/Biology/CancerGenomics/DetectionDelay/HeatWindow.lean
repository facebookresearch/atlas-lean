/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.HeatPotential
public import Domains.Biology.CancerGenomics.DetectionDelay.LocalHeat
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial localization and its derivative

Apply the cutoff representation on small translates of a fixed spatial interval.
Differentiation with respect to the translation gives a representation of the spatial
derivative with the same cutoff. In particular there is no need to differentiate the
heat equation with respect to space.
-/

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.PDE.HeatKernel

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {a b c d A B D T t x r δ : ℝ}
variable {w wt wy wyy H Hy : ℝ → ℝ → ℝ}

/-- Continuous data for the backward heat equation on `[0,T] × [a,b]`, with the time
partial and equation required only at interior times. Spatial derivatives are required
also at the endpoints of the spatial interval. -/
structure HeatField (D T a b : ℝ) (w wt wy wyy H : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc a b)
  time : ContinuousOn (Function.uncurry wt) (Icc 0 T ×ˢ Icc a b)
  space : ContinuousOn (Function.uncurry wy) (Icc 0 T ×ˢ Icc a b)
  source : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc a b)
  dt : ∀ s ∈ Ioo 0 T, ∀ y ∈ Icc a b, HasDerivAt (fun q => w q y) (wt s y) s
  dy : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, HasDerivAt (w s) (wy s y) y ∧
    HasDerivAt (wy s) (wyy s y) y
  eq : ∀ s ∈ Ioo 0 T, ∀ y ∈ Icc a b, wt s y + D * wyy s y = -H s y

/-- A twice differentiable spatial cutoff, with continuous derivatives through order two,
vanishing through order two at `a,b`, equal to one on `[c,d]`, and with first derivative
vanishing within distance `δ` of that interval. -/
structure HeatCutoff (a b c d δ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  left : χ a = 0 ∧ deriv χ a = 0 ∧ deriv (deriv χ) a = 0
  right : χ b = 0 ∧ deriv χ b = 0 ∧ deriv (deriv χ) b = 0
  one : ∀ x ∈ Icc c d, χ x = 1
  gap : ∀ x ∈ Icc c d, ∀ y, deriv χ y ≠ 0 → δ ≤ |x - y|

/-- For `a < c ≤ d < b` there is a cutoff with a strictly positive separation. -/
theorem exists_heatCutoff (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    ∃ δ > 0, ∃ χ, HeatCutoff a b c d δ χ := by
  let m := (c + d) / 2
  let r := (d - c) / 2
  let δ := min (c - a) (b - d) / 4
  have hp : 0 < δ := div_pos (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)) (by norm_num)
  have hl : 4 * δ ≤ c - a := by unfold δ; linarith [min_le_left (c - a) (b - d)]
  have hr : 4 * δ ≤ b - d := by unfold δ; linarith [min_le_right (c - a) (b - d)]
  let χ : ContDiffBump m := ⟨r + δ, r + 2 * δ, by unfold r; linarith, by linarith⟩
  have he (y : ℝ) (hy : r + 2 * δ < |y - m|) :
      χ y = 0 ∧ deriv χ y = 0 ∧ deriv (deriv χ) y = 0 := by
    have h : y ∉ tsupport (χ : ℝ → ℝ) := by
      rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq]
      exact not_le.mpr hy
    exact ⟨χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hy.le), deriv_of_notMem_tsupport h,
      deriv_of_notMem_tsupport (fun H => h (tsupport_deriv_subset H))⟩
  have hm (x) (hx : x ∈ Icc c d) : |x - m| ≤ r := by
    unfold r m
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨δ, hp, χ, χ.contDiff (n := 2), he a ?_, he b ?_, ?_, ?_⟩
  · unfold r m
    exact lt_of_lt_of_le (by linarith) (neg_le_abs (a - (c + d) / 2))
  · unfold r m
    exact lt_of_lt_of_le (by linarith) (le_abs_self (b - (c + d) / 2))
  · intro x hx
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (hm x hx).trans (le_add_of_nonneg_right hp.le)
  · intro x hx y hy
    by_contra! hh
    have h : y ∈ Metric.ball m χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq]
      change |y - m| < r + δ
      rw [show y - m = (x - m) + -(x - y) by ring]
      exact (abs_add_le ..).trans_lt (add_lt_add_of_le_of_lt (hm x hx) (by rwa [abs_neg]))
    apply hy
    rw [(χ.eventuallyEq_one_of_mem_ball h).deriv_eq]
    exact (hasDerivAt_const y (1 : ℝ)).deriv

variable {χ : ℝ → ℝ}

/-- Terminal, source, and flux data for the cutoff representation at spatial translation
`z`. The cutoff itself remains fixed as the fields move. -/
def cutoffData (χ : ℝ → ℝ) (D T : ℝ) (w H : ℝ → ℝ → ℝ) (z : ℝ) : HeatData where
  terminal y := χ y * w T (y + z)
  source s y := χ y * H s (y + z) + D * deriv (deriv χ) y * w s (y + z)
  flux s y := -2 * D * deriv χ y * w s (y + z)

private theorem translate_cont {f : ℝ → ℝ → ℝ} {z : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc A B))
    (ht : 0 ≤ t) (hz : ∀ y ∈ Icc a b, y + z ∈ Icc A B) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 (p.2 + z)) (Icc t T ×ˢ Icc a b) := by
  exact hf.comp (f := fun p : ℝ × ℝ => (p.1, p.2 + z)) (by fun_prop)
    (fun _ h => ⟨⟨ht.trans h.1.1, h.1.2⟩, hz _ h.2⟩)

private theorem cc (hc : HeatCutoff a b c d δ χ) :
    Continuous χ ∧ Continuous (deriv χ) ∧ Continuous (deriv (deriv χ)) := by
  have hd : ContDiff ℝ 1 (deriv χ) := hc.smooth.deriv'
  exact ⟨hc.smooth.continuous, hd.continuous, hd.continuous_deriv_one⟩

private theorem represent (hc : HeatCutoff a b c d δ χ) (hD : 0 < D)
    (h : HeatField D T A B w wt wy wyy H) (ht : t ∈ Ico 0 T)
    (hx : x ∈ Icc c d) (hsub : Icc c d ⊆ Icc a b)
    {z : ℝ} (hz : ∀ y ∈ Icc a b, y + z ∈ Icc A B) :
    w t (x + z) = (cutoffData χ D T w H z).potential false D a b T t x := by
  obtain ⟨hc0, hc1, hc2⟩ := cc hc
  have hs {s : ℝ} (hs : s ∈ Ioo t T) : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs.1, hs.2⟩
  have hsp {s : ℝ} (hs : s ∈ Icc t T) : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
  have he := local_heat (w := fun s y => w s (y + z)) (wt := fun s y => wt s (y + z))
    (wy := fun s y => wy s (y + z)) (wyy := fun s y => wyy s (y + z))
    (H := fun s y => H s (y + z)) hD ht.1 ht.2 (hsub hx) hc0.continuousOn hc1.continuousOn
    hc2.continuousOn (hc.one x hx) hc.left hc.right (fun y _ =>
      ⟨(hc.smooth.differentiable (by norm_num) y).hasDerivAt,
        (hc.smooth.differentiable_deriv_two y).hasDerivAt⟩)
    (translate_cont h.value ht.1 hz) (translate_cont h.time ht.1 hz)
    (translate_cont h.space ht.1 hz) (translate_cont h.source ht.1 hz)
    (fun s hst y hy => h.dt s (hs hst) _ (hz y hy)) (by
      intro s hst y hy
      obtain ⟨hd, hd'⟩ := h.dy s (hsp hst) _ (hz y (mem_Icc_of_Ioo hy))
      have e := (hasDerivAt_id' y).add_const z
      simpa only [Function.comp_def, mul_one] using! And.intro (hd.comp y e) (hd'.comp y e))
    (fun s hst y hy => h.eq s (hs hst) _ (hz y (mem_Icc_of_Ioo hy)))
  rw [he]
  unfold HeatData.potential HeatData.term convolve
  congr 1
  · simp [cutoffData, pairing]
  · apply intervalIntegral.integral_congr
    intro s _
    apply intervalIntegral.integral_congr
    intro y _
    simp [cutoffData, pairing]
    ring

private theorem bounds (hc : HeatCutoff a b c d δ χ) (D : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∃ M ≥ 0, ∀ (w H : ℝ → ℝ → ℝ) (z : ℝ) (T : ℝ), 0 ≤ T →
      ContinuousOn (fun p : ℝ × ℝ => w p.1 (p.2 + z)) (Icc 0 T ×ˢ Icc a b) →
      ContinuousOn (fun p : ℝ × ℝ => H p.1 (p.2 + z)) (Icc 0 T ×ˢ Icc a b) →
      (∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |w s (y + z)| + |H s (y + z)| ≤ N) →
      (cutoffData χ D T w H z).Regular a b T M δ (Icc c d) := by
  obtain ⟨h0, h1, h2⟩ := cc hc
  have hg : Continuous (fun y => |χ y| + |D * deriv (deriv χ) y| + |-2 * D * deriv χ y|) :=
    (h0.abs.add (h2.const_mul D).abs).add (h1.const_mul (-2 * D)).abs
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max L 0 * N, by positivity, ?_⟩
  intro w H z T hT hw hH hb
  have ha (y) (hy : y ∈ Icc a b) :
      |χ y| + |D * deriv (deriv χ) y| + |-2 * D * deriv χ y| ≤ max L 0 := by
    have h := (hL y hy).trans (le_max_left L 0)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hl (s) (hs : s ∈ Icc 0 T) (y) (hy : y ∈ Icc a b) :
      |w s (y + z)| ≤ N ∧ |H s (y + z)| ≤ N :=
    ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hb s hs y hy),
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hb s hs y hy)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h0.continuousOn.mul (hw.comp (f := fun y => (T, y)) (by fun_prop)
      (fun _ hy => ⟨⟨hT, le_rfl⟩, hy⟩))
  · exact (((h0.comp continuous_snd).continuousOn).mul hH).add
      ((((h2.const_mul D).comp continuous_snd).continuousOn).mul hw)
  · exact (((h1.const_mul (-2 * D)).comp continuous_snd).continuousOn).mul hw
  · intro y hy
    simp only [cutoffData, abs_mul]
    have hχ : |χ y| ≤ max L 0 := by
      linarith [ha y hy, abs_nonneg (D * deriv (deriv χ) y), abs_nonneg (-2 * D * deriv χ y)]
    exact mul_le_mul hχ (hl T ⟨hT, le_rfl⟩ y hy).1 (abs_nonneg _) (by positivity)
  · intro s hs y hy
    obtain ⟨hw', hH'⟩ := hl s hs y hy
    simp only [cutoffData]
    apply (add_le_add (abs_add_le ..) le_rfl).trans
    rw [abs_mul (χ y), abs_mul (D * _), abs_mul (-2 * D * _)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ha y hy) hN)
    rw [add_mul, add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hH' (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hw' (abs_nonneg _))) (mul_le_mul_of_nonneg_left hw' (abs_nonneg _))
  · intro x hx s hs y hy hne
    apply hc.gap x hx y
    intro he
    exact hne (by simp [cutoffData, he])

private theorem param_cont (hc : HeatCutoff a b c d δ χ) (D : ℝ) (hT : 0 ≤ T)
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc A B))
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc A B))
    (hz : ∀ z ∈ Icc (-r) r, ∀ y ∈ Icc a b, y + z ∈ Icc A B) :
    ContinuousOn (fun q : ℝ × ℝ => (cutoffData χ D T w H q.1).terminal q.2)
      (Icc (-r) r ×ˢ Icc a b) ∧ ∀ s ∈ Icc 0 T,
      ContinuousOn (fun q : ℝ × ℝ => (cutoffData χ D T w H q.1).source s q.2)
        (Icc (-r) r ×ˢ Icc a b) ∧
      ContinuousOn (fun q : ℝ × ℝ => (cutoffData χ D T w H q.1).flux s q.2)
        (Icc (-r) r ×ˢ Icc a b) := by
  obtain ⟨h0, h1, h2⟩ := cc hc
  have ct {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc A B))
      {s : ℝ} (hs : s ∈ Icc 0 T) :
      ContinuousOn (fun q : ℝ × ℝ => f s (q.2 + q.1)) (Icc (-r) r ×ˢ Icc a b) :=
    (hf.uncurry_left s hs).comp (f := fun q : ℝ × ℝ => q.2 + q.1) (by fun_prop)
      (fun _ h => hz _ h.1 _ h.2)
  refine ⟨(h0.comp continuous_snd).continuousOn.mul (ct hw ⟨hT, le_rfl⟩), fun s hs => ?_⟩
  exact ⟨((h0.comp continuous_snd).continuousOn.mul (ct hH hs)).add
      (((h2.const_mul D).comp continuous_snd).continuousOn.mul (ct hw hs)),
    ((h1.const_mul (-2 * D)).comp continuous_snd).continuousOn.mul (ct hw hs)⟩

private theorem represent_deriv (hc : HeatCutoff a b c d δ χ) (hD : 0 < D) (hd : 0 < δ)
    (h : HeatField D T A B w wt wy wyy H) (ht : t ∈ Ico 0 T)
    (hx : x ∈ Icc c d) (hsub : Icc c d ⊆ Icc a b)
    (hHy : ContinuousOn (Function.uncurry Hy) (Icc 0 T ×ˢ Icc A B))
    (dH : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc A B, HasDerivAt (H s) (Hy s y) y)
    (hr : 0 < r) (hz : ∀ z ∈ Icc (-r) r, ∀ y ∈ Icc a b, y + z ∈ Icc A B) :
    wy t x = (cutoffData χ D T wy Hy 0).potential false D a b T t x := by
  have hT := ht.1.trans ht.2.le
  have hx' := hsub hx
  have hab := hx'.1.trans hx'.2
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
  have hR := (h.value.abs.add h.source.abs).add (h.space.abs.add hHy.abs)
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hR
  obtain ⟨M, hM, hb⟩ := bounds hc D (le_max_right N 0)
  have hl (z) (hz' : z ∈ Icc (-r) r) (s) (hs : s ∈ Icc 0 T) (y) (hy : y ∈ Icc a b) :
      |w s (y + z)| + |H s (y + z)| ≤ max N 0 ∧ |wy s (y + z)| + |Hy s (y + z)| ≤ max N 0 := by
    have he := (hN (s, y + z) ⟨hs, hz z hz' y hy⟩).trans (le_max_left N 0)
    simp only [Real.norm_eq_abs, Pi.add_apply, Function.uncurry_apply_pair] at he
    have he' := (le_abs_self _).trans he
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans he',
      (le_add_of_nonneg_left (by positivity)).trans he'⟩
  have d : HasDerivAt (fun z => (cutoffData χ D T w H z).potential false D a b T t x)
      ((cutoffData χ D T wy Hy 0).potential false D a b T t x) 0 := by
    refine HeatData.potential_param (U := cutoffData χ D T w H) (V := cutoffData χ D T wy Hy)
      hab hD hM hd hx ht h0 (fun z hz' => hb w H z T hT
        (translate_cont h.value le_rfl (hz z hz')) (translate_cont h.source le_rfl (hz z hz'))
        (fun s hs y hy => (hl z hz' s hs y hy).1)) (fun z hz' => hb wy Hy z T hT
        (translate_cont h.space le_rfl (hz z hz')) (translate_cont hHy le_rfl (hz z hz'))
        (fun s hs y hy => (hl z hz' s hs y hy).2)) ?_ ?_
    · intro W hW
      rcases hW with rfl | hW
      · exact param_cont hc D hT h.value h.source hz
      · rw [Set.mem_singleton_iff] at hW
        exact hW.symm ▸ param_cont hc D hT h.space hHy hz
    intro z hz' y hy
    have comp {g : ℝ → ℝ} {v : ℝ} (dg : HasDerivAt g v (y + z)) :
        HasDerivAt (fun p => g (y + p)) v z := by
      simpa only [Function.comp_def, mul_one] using! dg.comp z ((hasDerivAt_id' z).const_add y)
    have dw (s) (hs : s ∈ Icc 0 T) := comp (h.dy s hs _ (hz z hz' y hy)).1
    refine ⟨(dw T ⟨hT, le_rfl⟩).const_mul _, fun s hs => ?_⟩
    exact ⟨((comp (dH s hs _ (hz z hz' y hy))).const_mul (χ y)).add
      ((dw s hs).const_mul (D * deriv (deriv χ) y)), (dw s hs).const_mul (-2 * D * deriv χ y)⟩
  have hxx := hz 0 (mem_Icc_of_Ioo h0) x hx'
  rw [add_zero] at hxx
  have dw := (h.dy t (mem_Icc_of_Ico ht) x hxx).1
  have dd : HasDerivAt (fun z => w t (x + z)) (wy t x) 0 := by
    simpa only [Function.comp_def, mul_one, add_zero] using!
      (show HasDerivAt (w t) (wy t x) (x + 0) by simpa).comp 0 ((hasDerivAt_id' 0).const_add x)
  apply dd.unique
  apply d.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds h0.1 h0.2] with z hz'
  exact represent hc hD h ht hx hsub (hz z hz')

/-- A field `w` and source `H` are continuous on the closed rectangle and give the
order-zero cutoff formula on every strictly smaller spatial interval at times in
`[0,T)`. This records no differentiability of the source or field. -/
structure HeatRepresentation (D T A B : ℝ) (w H : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc A B)
  source : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ Icc A B)
  formula : ∀ {a b c d δ : ℝ} {χ : ℝ → ℝ}, HeatCutoff a b c d δ χ → 0 < δ →
    A < a → b < B → Icc c d ⊆ Icc a b → ∀ t ∈ Ico 0 T, ∀ x ∈ Icc c d,
      w t x = (cutoffData χ D T w H 0).potential false D a b T t x

/-- For `D > 0` a backward heat field has the cutoff representation on strictly
smaller intervals. -/
theorem HeatField.representation (hD : 0 < D) (h : HeatField D T A B w wt wy wyy H) :
    HeatRepresentation D T A B w H := by
  refine ⟨h.value, h.source, ?_⟩
  intro a b c d δ χ hc _ hA hB hsub t ht x hx
  have hz : ∀ y ∈ Icc a b, y + 0 ∈ Icc A B := fun y hy => by
    rw [add_zero]
    exact ⟨hA.le.trans hy.1, hy.2.trans hB.le⟩
  simpa only [add_zero] using represent hc hD h ht hx hsub hz

/-- For `D > 0`, if the source has a continuous spatial derivative, the first spatial derivative of
a backward heat field has the cutoff representation with this differentiated source. -/
theorem HeatField.derivative_representation (hD : 0 < D) (h : HeatField D T A B w wt wy wyy H)
    (hHy : ContinuousOn (Function.uncurry Hy) (Icc 0 T ×ˢ Icc A B))
    (dH : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc A B, HasDerivAt (H s) (Hy s y) y) :
    HeatRepresentation D T A B wy Hy := by
  refine ⟨h.space, hHy, ?_⟩
  intro a b c d δ χ hc hd hA hB hsub t ht x hx
  let r := min (a - A) (B - b)
  have hr : 0 < r := lt_min (sub_pos.mpr hA) (sub_pos.mpr hB)
  apply represent_deriv hc hD hd h ht hx hsub hHy dH hr
  intro z hz y hy
  have h₁ : r ≤ a - A := min_le_left ..
  have h₂ : r ≤ B - b := min_le_right ..
  exact ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩

/-- The limit along the natural numbers of the field values, used only at points
where the sequence converges. -/
def fieldLimit (f : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) := atTop.limUnder (fun n => f n t x)

private theorem uniform_from_cauchy {U : ℕ → ℝ × ℝ → ℝ} {f : ℕ → ℝ → ℝ → ℝ}
    {K : Set (ℝ × ℝ)} (h : UniformCauchySeqOn U atTop K)
    (he : ∀ᶠ n in atTop, EqOn (U n) (Function.uncurry (f n)) K) :
    TendstoUniformlyOn (fun n => Function.uncurry (f n)) (Function.uncurry (fieldLimit f))
      atTop K := by
  apply TendstoUniformlyOn.congr _ he
  apply h.tendstoUniformlyOn_of_tendsto
  intro p hp
  have eq : (fun n => U n p) =ᶠ[atTop] fun n => f n p.1 p.2 := he.mono fun _ hn => hn hp
  have hh := (h.cauchySeq hp).tendsto_limUnder
  have he' := (hh.congr' eq).limUnder_eq
  change Tendsto _ _ (𝓝 (atTop.limUnder fun n => f n p.1 p.2))
  rw [he']
  exact hh

/-- For `D > 0`, on `[0,S] × [c,d]` with `0 ≤ S < T` and `A < c ≤ d < B`, the fields
and their first spatial derivatives converge
uniformly to their respective pointwise limits, provided the fields and sources converge
pointwise, are eventually uniformly bounded, and eventually satisfy the cutoff formula.
The spatial derivatives need only exist on the original rectangle. -/
theorem HeatRepresentation.uniform_limit {W Y F : ℕ → ℝ → ℝ → ℝ} {S N : ℝ}
    (hD : 0 < D) (hS : S ∈ Ico 0 T) (hA : A < c) (hcd : c ≤ d) (hB : d < B)
    (hN : 0 ≤ N)
    (hr : ∀ᶠ n in atTop, HeatRepresentation D T A B (W n) (F n) ∧
      ∀ s ∈ Icc 0 T, ∀ y ∈ Icc A B, |W n s y| + |F n s y| ≤ N ∧
        HasDerivAt (W n s) (Y n s y) y)
    (hp : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc A B, ∃ w h,
      Tendsto (fun n => W n s y) atTop (𝓝 w) ∧ Tendsto (fun n => F n s y) atTop (𝓝 h)) :
    TendstoUniformlyOn (fun n => Function.uncurry (W n)) (Function.uncurry (fieldLimit W))
        atTop (Icc 0 S ×ˢ Icc c d) ∧
      TendstoUniformlyOn (fun n => Function.uncurry (Y n)) (Function.uncurry (fieldLimit Y))
        atTop (Icc 0 S ×ˢ Icc c d) := by
  obtain ⟨a, ha, hac⟩ := exists_between hA
  obtain ⟨b, hdb, hb⟩ := exists_between hB
  obtain ⟨p, hap, hpc⟩ := exists_between hac
  obtain ⟨q, hdq, hqb⟩ := exists_between hdb
  have hab := hac.le.trans (hcd.trans hdb.le)
  have hT := hS.1.trans hS.2.le
  have sub : Icc p q ⊆ Icc a b := Icc_subset_Icc hap.le hqb.le
  have sub' : Icc a b ⊆ Icc A B := Icc_subset_Icc ha.le hb.le
  have hxy (x) (hx : x ∈ Icc c d) : Icc p q ∈ 𝓝 x :=
    Icc_mem_nhds (hpc.trans_le hx.1) (hx.2.trans_lt hdq)
  obtain ⟨δ, hd, χ, hc⟩ := exists_heatCutoff hap (hpc.le.trans (hcd.trans hdq.le)) hqb
  let U (n) := cutoffData χ D T (W n) (F n) 0
  obtain ⟨M, hm, hM⟩ := bounds hc D hN
  have hz : ∀ y ∈ Icc a b, y + 0 ∈ Icc A B := fun y hy => by simpa using sub' hy
  have hu : ∀ᶠ n in atTop, (U n).Regular a b T M δ (Icc p q) := by
    filter_upwards [hr] with n hn
    exact hM _ _ _ _ hT (translate_cont hn.1.value le_rfl hz)
      (translate_cont hn.1.source le_rfl hz) (fun s hs y hy => (hn.2 s hs _ (hz y hy)).1)
  have hu' (j) := HeatData.uniformCauchy_potential j hab hD hS hm hd hu (by
    intro y hy
    obtain ⟨w, _, hw, _⟩ := hp T ⟨hT, le_rfl⟩ _ (hz y hy)
    exact ⟨_, hw.const_mul (χ y)⟩) (by
    intro s hs y hy
    obtain ⟨w, h, hw, hf⟩ := hp s hs _ (hz y hy)
    exact ⟨_, _, (hf.const_mul (χ y)).add (hw.const_mul (D * deriv (deriv χ) y)),
      hw.const_mul (-2 * D * deriv χ y)⟩)
  have subK : Icc 0 S ×ˢ Icc c d ⊆ Icc 0 S ×ˢ Icc p q :=
    fun z h => ⟨h.1, mem_of_mem_nhds (hxy z.2 h.2)⟩
  refine ⟨uniform_from_cauchy ((hu' false).mono subK) ?_,
    uniform_from_cauchy ((hu' true).mono subK) ?_⟩
  · filter_upwards [hr] with n hn z hz
    exact (hn.1.formula hc hd ha hb sub z.1 ⟨hz.1.1, hz.1.2.trans_lt hS.2⟩
      z.2 (subK hz).2).symm
  · filter_upwards [hr, hu] with n hn hu' z hz
    have ht : z.1 ∈ Ico 0 T := ⟨hz.1.1, hz.1.2.trans_lt hS.2⟩
    have ha' := hxy z.2 hz.2
    have hd' := HeatData.potential_deriv hu' hab hD hm hd ha' ht
    have de : HasDerivAt (W n z.1) ((U n).potential true D a b T z.1 z.2) z.2 := by
      apply hd'.congr_of_eventuallyEq
      filter_upwards [ha'] with y hy
      exact hn.1.formula hc hd ha hb sub _ ht _ hy
    exact de.unique (hn.2 _ (mem_Icc_of_Ico ht) _ (sub' (sub (subK hz).2))).2

end

end Domains.Biology.CancerGenomics.DetectionDelay
