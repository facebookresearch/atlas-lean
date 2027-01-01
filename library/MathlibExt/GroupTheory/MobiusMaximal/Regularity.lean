/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MobiusMaximal.Displacement
public import MathlibExt.GroupTheory.MobiusMaximal.Transitive
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Regularity forced by supporting inequalities

Apply displacement oscillation to translations conjugated by an increasing bijection. On a
compact interval, values at finitely many points of differentiability control the size of the
whole displacement. Dividing by the translation parameter now gives a continuous limit.
-/

open Set Filter Topology

noncomputable section

namespace MobiusMaximal

/-- Translation by `t` conjugated by `f`. -/
@[expose] public def flow (f : ℝ ≃o ℝ) (t : ℝ) : ℝ ≃o ℝ :=
  (f.symm.trans (OrderIso.addRight t)).trans f

/-- For each choice of endpoint there is a configuration supported at that endpoint for
all conjugated translations. The distinguished point has coordinate zero. -/
@[expose] public def EndSupports (f : ℝ ≃o ℝ) : Prop :=
  ∀ left : Bool, ∃ (n : ℕ) (j : Fin n) (q w : Fin n → ℝ), Function.Injective q ∧
    q j = 0 ∧ w j ≠ 0 ∧ (∀ i, if left then 0 ≤ q i else q i ≤ 0) ∧
    ∀ t, Supports Finset.univ q w (flow f t)

variable {f : ℝ ≃o ℝ} {L R : ℝ}

private lemma flow_symm (f : ℝ ≃o ℝ) (t : ℝ) : (flow f t).symm = flow f (-t) := by
  ext x
  simp [flow]

private def delta (f : ℝ ≃o ℝ) (L R t : ℝ) : C(Icc L R, ℝ) where
  toFun x := shift (flow f t) x
  continuous_toFun := by unfold shift; fun_prop

private def size (f : ℝ ≃o ℝ) (L R t : ℝ) := max ‖delta f L R t‖ ‖delta f L R (-t)‖

private lemma size_zero (f : ℝ ≃o ℝ) (L R : ℝ) : Tendsto (size f L R) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (delta f L R) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × Icc L R => f (f.symm p.2 + p.1) - p.2.val
    fun_prop
  have he : delta f L R 0 = 0 := by
    ext x
    change f (f.symm x + 0) - x.val = 0
    simp
  have hs : Continuous (size f L R) := hc.norm.max (hc.comp continuous_neg).norm
  simpa [size, he] using (hs.tendsto 0)

private lemma size_ge (f : ℝ ≃o ℝ) (L R t : ℝ) : 0 ≤ size f L R t :=
  (norm_nonneg _).trans (le_max_left _ _)

private lemma shift_le_size (f : ℝ ≃o ℝ) (L R t : ℝ) (x : ℝ) (hx : x ∈ Icc L R) :
    |shift (flow f t) x| ≤ size f L R t := by
  rw [← Real.norm_eq_abs]
  exact ((delta f L R t).norm_coe_le_norm ⟨x, hx⟩).trans (le_max_left _ _)

private lemma size_neg (f : ℝ ≃o ℝ) (L R t : ℝ) : size f L R (-t) = size f L R t := by
  simp [size, max_comm]

private lemma local_osc (hf : EndSupports f) (hLR : L < R) {z : ℝ} (hz : z ∈ Icc L R) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc L R, |x - z| < r → ∀ y ∈ Icc L R, |y - z| < r →
        |shift (flow f t) y - shift (flow f t) x| ≤
          C * (size f L R t * (3 * size f L R t + |x - y|)) := by
  classical
  obtain ⟨n, j, q, w, hq, hzq, hw, hs, h⟩ := hf (decide (z < R))
  have hstep (i : Fin n) : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      i ≠ j → q i * b + z ∈ Ioo L R ∧ q i * (2 * b) + z ∈ Ioo L R := by
    have h₁ : Tendsto (fun b : ℝ => q i * b + z) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun b : ℝ => q i * b + z) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have h₂ : Tendsto (fun b : ℝ => q i * (2 * b) + z) (𝓝[>] 0) (𝓝 z) := by
      have hc : Continuous (fun b : ℝ => q i * (2 * b) + z) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    by_cases hzr : z < R
    · filter_upwards [self_mem_nhdsWithin, h₁.eventually (gt_mem_nhds hzr),
        h₂.eventually (gt_mem_nhds hzr)] with b hb h₃ h₄ hne
      have hp : 0 < q i := lt_of_le_of_ne (by simpa [hzr] using hs i)
        (fun he => hne (hq (he.symm.trans hzq.symm)))
      have hb' : 0 < b := hb
      exact ⟨⟨by linarith [hz.1, mul_pos hp hb'], h₃⟩, ⟨by linarith [hz.1, mul_pos hp hb'], h₄⟩⟩
    · have hzl : L < z := by linarith
      filter_upwards [self_mem_nhdsWithin, h₁.eventually (lt_mem_nhds hzl),
        h₂.eventually (lt_mem_nhds hzl)] with b hb h₃ h₄ hne
      have hp : q i < 0 := lt_of_le_of_ne (by simpa [hzr] using hs i)
        (fun he => hne (hq (he.trans hzq.symm)))
      have hb' : 0 < b := hb
      exact ⟨⟨h₃, by linarith [hz.2, mul_neg_of_neg_of_pos hp hb']⟩,
        ⟨h₄, by linarith [hz.2, mul_neg_of_neg_of_pos hp hb']⟩⟩
  have pos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b, hb, hbq⟩ := (pos.and (eventually_all.mpr hstep)).exists
  have hb' : 0 < b := hb
  obtain ⟨C, hC, hosc⟩ :=
    shift_oscillation Finset.univ q w j (Finset.mem_univ _) hzq hw hq hb'
  have hr (i : Fin n) : ∀ᶠ r in 𝓝[>] (0 : ℝ), i ≠ j →
      q i * b + z ∈ Icc (L + 2 * r) (R - 2 * r) ∧
        q i * (2 * b) + z ∈ Icc (L + 2 * r) (R - 2 * r) := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hne => (hne he).elim
    obtain ⟨⟨hl, hu⟩, hl', hu'⟩ := hbq i he
    have hsmall (u : ℝ) (hu : 0 < u) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < u :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hu)
    filter_upwards [hsmall ((q i * b + z - L) / 2) (by linarith),
      hsmall ((R - (q i * b + z)) / 2) (by linarith),
      hsmall ((q i * (2 * b) + z - L) / 2) (by linarith),
      hsmall ((R - (q i * (2 * b) + z)) / 2) (by linarith)] with r h₁ h₂ h₃ h₄ _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, hr', hrq⟩ := (pos.and (eventually_all.mpr hr)).exists
  have hr0 : 0 < r := hr'
  refine ⟨C, hC, r, hr0, ?_⟩
  filter_upwards [(size_zero f L R).eventually (gt_mem_nhds hr0)] with t ht x hx hx' y hy hy'
  have hi (u : ℝ) (hu : u ∈ Icc L R) : |shift (flow f t).symm u| ≤ size f L R t := by
    rw [flow_symm, ← size_neg f L R t]
    exact shift_le_size f L R (-t) u hu
  apply hosc _ _ _ _ _ _ (size_ge f L R t) hx hy (h t) (by rw [flow_symm]; exact h (-t))
    (shift_le_size f L R t) hi
  intro a ha i _ hne
  obtain ⟨⟨hl, hu⟩, hl', hu'⟩ := hrq i hne
  have haux (u : ℝ) (huz : |u - z| < r) :
      q i * a + u ∈ Icc (L + size f L R t) (R - size f L R t) := by
    have htt : size f L R t < r := ht
    rw [abs_lt] at huz
    rcases le_total 0 (q i) with hp | hp
    · constructor <;>
        linarith [mul_le_mul_of_nonneg_left ha.1 hp, mul_le_mul_of_nonneg_left ha.2 hp]
    · constructor <;>
        linarith [mul_le_mul_of_nonpos_left ha.1 hp, mul_le_mul_of_nonpos_left ha.2 hp]
  exact ⟨haux y hy', haux x hx'⟩

private def rate (f : ℝ ≃o ℝ) (x t : ℝ) := t⁻¹ * shift (flow f t) x

private lemma rate_iff (x c : ℝ) : Tendsto (rate f x) (𝓝[≠] 0) (𝓝 c) ↔
    HasDerivAt f c (f.symm x) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [OrderIso.apply_symm_apply, smul_eq_mul]
  rfl

private lemma anchor (f : ℝ ≃o ℝ) (hLR : L < R) {z δ : ℝ} (hz : z ∈ Icc L R) (hδ : 0 < δ) :
    ∃ y ∈ Icc L R, |y - z| < δ ∧ ∃ c, Tendsto (rate f y) (𝓝[≠] 0) (𝓝 c) := by
  have hd := f.surjective.denseRange.dense_image f.continuous
    (MeasureTheory.Measure.dense_of_ae f.monotone.ae_differentiableAt)
  have hh : max L (z - δ) < min R (z + δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hLR, by linarith [hz.1]⟩, ⟨by linarith [hz.2], by linarith⟩⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hl, hu⟩ := hd.exists_between hh
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hl
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp hu
  refine ⟨f s, ⟨h₁.le, h₃.le⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, deriv f s, ?_⟩
  rw [rate_iff, OrderIso.symm_apply_apply]
  exact (show DifferentiableAt ℝ f s from hs).hasDerivAt

private lemma anchor_bound {y c : ℝ} (h : Tendsto (rate f y) (𝓝[≠] 0) (𝓝 c)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |shift (flow f t) y| ≤ (|c| + 1) * |t| := by
  have he := h.abs.eventually_le_const (show |c| < |c| + 1 by linarith)
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  by_cases h0 : t = 0
  · simp [h0, shift, flow]
  specialize ht h0
  rw [rate, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h0), mul_comm] at ht
  exact ht

private lemma size_bound (hf : EndSupports f) (hLR : L < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝 (0 : ℝ), size f L R t ≤ K * |t| := by
  let d := size f L R
  have H : ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc L R, |shift (flow f t) x| ≤ B * |t| + d t / 2 := by
    apply isCompact_Icc.induction_on (p := fun S => ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ x ∈ S, |shift (flow f t) x| ≤ B * |t| + d t / 2)
    · exact ⟨1, one_pos, Eventually.of_forall fun _ _ hx => (notMem_empty _ hx).elim⟩
    · rintro s u hsu ⟨B, hB, he⟩
      exact ⟨B, hB, he.mono fun _ ht x hx => ht x (hsu hx)⟩
    · rintro s u ⟨A, hA, he⟩ ⟨B, hB, he'⟩
      refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
      filter_upwards [he, he'] with t ht ht' x hx
      rcases hx with hs | hu
      · exact (ht x hs).trans (by gcongr; exact le_max_left _ _)
      · exact (ht' x hu).trans (by gcongr; exact le_max_right _ _)
    · intro z hz
      obtain ⟨C, hC, r, hr, ho⟩ := local_osc hf hLR hz
      let δ := min r (1 / (10 * C))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hδr : δ ≤ r := min_le_left _ _
      have hδC : δ * (10 * C) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 10 * C)).mp
        (min_le_right _ _)
      obtain ⟨y, hy, hy', c, hc⟩ := anchor f hLR hz hδ
      refine ⟨{x | |x - z| < δ} ∩ Icc L R, ?_, |c| + 1, by positivity, ?_⟩
      · rw [inter_comm]
        apply inter_mem_nhdsWithin
        simpa only [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds z hδ
      filter_upwards [ho, anchor_bound hc, (size_zero f L R).eventually (gt_mem_nhds hδ)]
        with t ht ha hd x hx
      have hx' : |x - z| < δ := hx.1
      have hxy : |y - x| ≤ 2 * δ := by linarith [abs_sub_le y z x, abs_sub_comm z x]
      have hdt : d t < δ := hd
      have h₁ : C * (3 * d t + |y - x|) ≤ 1 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 3 * d t + |y - x| ≤ 5 * δ by linarith) hC.le]
      have h₂ : d t * (C * (3 * d t + |y - x|)) ≤ d t * (1 / 2) :=
        mul_le_mul_of_nonneg_left h₁ (size_ge f L R t)
      have h₃ := ht y hy (hy'.trans_le hδr) x hx.2 (hx'.trans_le hδr)
      have h₄ := abs_sub_le (shift (flow f t) x) (shift (flow f t) y) 0
      simp only [sub_zero] at h₄
      dsimp [d] at *
      linarith
  obtain ⟨B, hB, he⟩ := H
  have he' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Icc L R,
      |shift (flow f (-t)) x| ≤ B * |-t| + d (-t) / 2 := by
    exact (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0 : ℝ))).eventually he
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [he, he'] with t ht ht'
  have hbound : d t ≤ B * |t| + d t / 2 := by
    have hn : 0 ≤ B * |t| + d t / 2 := by have := size_ge f L R t; unfold d; positivity
    refine max_le ((ContinuousMap.norm_le _ hn).mpr ?_) ((ContinuousMap.norm_le _ hn).mpr ?_)
    · intro x
      rw [Real.norm_eq_abs]
      exact ht x x.property
    · intro x
      rw [Real.norm_eq_abs]
      change |shift (flow f (-t)) x| ≤ _
      simpa only [d, size_neg, abs_neg] using ht' x x.property
  change d t ≤ _
  linarith

private lemma rate_osc (hf : EndSupports f) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y - z| < δ →
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), |rate f y t - rate f z t| ≤ ε := by
  let L := z - 1
  let R := z + 1
  have hLR : L < R := by dsimp [L, R]; linarith
  have hz : z ∈ Icc L R := ⟨by dsimp [L]; linarith, by dsimp [R]; linarith⟩
  obtain ⟨C, hC, r, hr, ho⟩ := local_osc hf hLR hz
  obtain ⟨K, hK, hk⟩ := size_bound hf hLR
  let δ := min (min 1 r) (ε / (4 * C * K))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he : δ * (4 * C * K) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4 * C * K)).mp
    (min_le_right _ _)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hy' := lt_min_iff.mp (hy.trans_le (min_le_left _ _))
  have hyJ : y ∈ Icc L R := by
    have := abs_lt.mp hy'.1
    dsimp [L, R]; constructor <;> linarith
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ho,
    eventually_nhdsWithin_of_eventually_nhds hk,
    eventually_nhdsWithin_of_eventually_nhds ((size_zero f L R).eventually_lt_const hδ)]
    with t ht hos hkt hdt
  have ht0 : t ≠ 0 := ht
  have hosc := hos z hz (by simpa) y hyJ hy'.2
  rw [rate, rate, ← mul_sub, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht0)]
  refine hosc.trans ?_
  have hd := size_ge f L R t
  rw [abs_sub_comm z y]
  calc
    _ ≤ C * (K * |t| * (3 * δ + δ)) := by gcongr
    _ = |t| * (δ * (4 * C * K)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)

private lemma rate_limit (hf : EndSupports f) (z : ℝ) :
    ∃ c, Tendsto (rate f z) (𝓝[≠] 0) (𝓝 c) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hosc⟩ := rate_osc hf z (show 0 < ε / 6 by positivity)
  obtain ⟨y, _, hy, c, hc⟩ := anchor f (show z - 1 < z + 1 by linarith)
    (show z ∈ Icc (z - 1) (z + 1) from ⟨by linarith, by linarith⟩) hδ
  refine ⟨Metric.ball c (ε / 2), ?_, fun x hx y hy' => ?_⟩
  · rw [mem_map]
    filter_upwards [hosc y hy, Metric.tendsto_nhds.mp hc (ε / 6) (by positivity)] with t h₁ h₂
    change dist (rate f z t) c < ε / 2
    rw [Real.dist_eq] at h₂ ⊢
    linarith [abs_sub_le (rate f z t) (rate f y t) c, abs_sub_comm (rate f z t) (rate f y t)]
  · rw [Metric.mem_ball] at hx hy'
    linarith [dist_triangle_right x y c]

private lemma velocity (hf : EndSupports f) :
    ∃ v : ℝ → ℝ, Continuous v ∧ ∀ x, HasDerivAt f (v (f x)) x := by
  choose v hv using rate_limit hf
  refine ⟨v, continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, he⟩ := rate_osc hf z (show 0 < ε / 2 by positivity)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    exact (le_of_tendsto ((hv y).sub (hv z)).abs (he y hy)).trans_lt (by linarith)
  · intro x
    simpa only [OrderIso.symm_apply_apply] using (rate_iff _ _).mp (hv (f x))

private lemma growth (hf : EndSupports f) {v : ℝ → ℝ} (hv : Continuous v)
    (hd : ∀ x, HasDerivAt f (v (f x)) x) : (∃ c, ∀ x, v x = c) ∨ Tendsto v atTop atTop := by
  obtain ⟨n, j, q, w, hq, _, hw, _, h⟩ := hf true
  have he (x a : ℝ) (ha : 0 < a) : ∑ i, w i * v (q i * a + x) = 0 := by
    let D (i : Fin n) (t : ℝ) := shift (flow f t) (q i * a + x)
    have hD (i : Fin n) : HasDerivAt (D i) (v (q i * a + x)) 0 := by
      let y := q i * a + x
      have hd' : HasDerivAt f (v y) (f.symm y + 0) := by
        simpa using hd (f.symm y)
      change HasDerivAt (fun t => f (f.symm y + t) - y) (v y) 0
      simpa only [mul_one, Function.comp_def] using
        ((hd'.comp (h := fun t => f.symm y + t) 0
          ((hasDerivAt_id' (0 : ℝ)).const_add _)).sub_const y)
    have h0 (i : Fin n) : D i 0 = 0 := by simp [D, shift, flow]
    let P (t : ℝ) := ∑ i, (w i * D i t - D i t ^ 2 / a)
    have hm : IsLocalMax P 0 := by
      refine Eventually.of_forall fun t => ?_
      change P t ≤ P 0
      simp only [P, h0, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, Finset.sum_const_zero, Finset.sum_sub_distrib, sub_nonpos]
      exact h t x a ha
    apply hm.hasDerivAt_eq_zero
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact (((hD i).const_mul (w i)).fun_sub (((hD i).pow 2).div_const a)).congr_deriv
      (by simp [h0])
  rcases growth_of_affine_relation hv hq (Finset.mem_univ j) hw he with hc | ht | ht
  · exact .inl hc
  · exact .inr ht
  · obtain ⟨x, hx⟩ := (ht.eventually (eventually_lt_atBot 0)).exists
    have hh := (hd (f.symm x)).nonneg_of_monotone f.monotone
    rw [f.apply_symm_apply] at hh
    exact (hx.not_ge hh).elim

/-- An increasing bijection whose conjugated translations and those of its inverse satisfy
support inequalities at both ends is a positive affine map. -/
public theorem affine_of_endSupports (hf : EndSupports f) (hi : EndSupports f.symm) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, f x = a * x + b := by
  obtain ⟨v, hv, hd⟩ := velocity hf
  obtain ⟨u, hu, he⟩ := velocity hi
  have hone (x : ℝ) : u x * v (f x) = 1 := by
    have hc := (he (f x)).comp x (hd x)
    rw [f.symm_apply_apply] at hc
    exact hc.unique ((hasDerivAt_id' x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => f.symm_apply_apply y))
  have ha : ∃ c, ∀ x, v x = c := by
    rcases growth hf hv hd with h | ht
    · exact h
    exfalso
    have ht' : Tendsto (fun x => u x * v (f x)) atTop atTop := by
      rcases growth hi hu he with ⟨c, hc⟩ | ht'
      · have hp : 0 < c := by
          have hn := (he (f 0)).nonneg_of_monotone f.symm.monotone
          rw [f.symm_apply_apply, hc] at hn
          apply hn.lt_of_ne
          intro hz
          have hh := hone 0
          rw [hc, ← hz, zero_mul] at hh
          exact zero_ne_one hh
        simp_rw [hc]
        exact (ht.comp f.tendsto_atTop).const_mul_atTop hp
      · exact ht'.atTop_mul_atTop₀ (ht.comp f.tendsto_atTop)
    obtain ⟨x, hx⟩ := (ht'.eventually (eventually_gt_atTop 1)).exists
    exact hx.ne (hone x).symm
  obtain ⟨a, ha⟩ := ha
  have hlin (x : ℝ) : HasDerivAt (fun y => f y - a * y) 0 x := by
    exact ((hd x).fun_sub ((hasDerivAt_id' x).const_mul a)).congr_deriv (by simp [ha])
  have heq (x : ℝ) : f x = a * x + f 0 := by
    have h := is_const_of_deriv_eq_zero (fun y => (hlin y).differentiableAt)
      (fun y => (hlin y).deriv) x 0
    linarith
  exact ⟨a, f 0, by linarith [heq 1, f.strictMono zero_lt_one], heq⟩

end MobiusMaximal
