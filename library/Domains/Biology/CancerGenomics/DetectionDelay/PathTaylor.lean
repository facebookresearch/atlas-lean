/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.WeightedMesh
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A pathwise chain rule up to a cut

Expand the change in space at the old time and the change in time at the new position.
The two Taylor estimates use only separate derivatives. Replacing the squared spatial
increment by the squared noise increment costs a vanishing multiple of elapsed time.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {a b l r σ : ℝ} {T : ℝ≥0} {u ut ux uxx : ℝ → ℝ → ℝ} {Y W B : ℝ → ℝ}

/-- A continuous path given on `[a,T]` by its starting value, the increments of
`σ W`, and the time integral of a continuous drift `B`. -/
structure Driven (T : ℝ≥0) (a σ : ℝ) (Y W B : ℝ → ℝ) : Prop where
  path : Continuous Y
  noise : Continuous W
  drift : Continuous B
  increment : ∀ s ∈ Icc a (T : ℝ), ∀ t ∈ Icc s (T : ℝ),
    Y t - Y s = σ * (W t - W s) + ∫ q in s..t, B q

/-- A test field with continuous time, first spatial, and second spatial partials on
`[a,T] × [l,r]`. The time derivative is relative to `[a,T]`; both spatial derivatives
are ordinary derivatives even at `l,r`. -/
structure TestField (a T l r : ℝ) (u ut ux uxx : ℝ → ℝ → ℝ) : Prop where
  value : ContinuousOn (Function.uncurry u) (Icc a T ×ˢ Icc l r)
  time : ContinuousOn (Function.uncurry ut) (Icc a T ×ˢ Icc l r)
  space : ContinuousOn (Function.uncurry ux) (Icc a T ×ˢ Icc l r)
  second : ContinuousOn (Function.uncurry uxx) (Icc a T ×ˢ Icc l r)
  deriv : ∀ s ∈ Icc a T, ∀ y ∈ Icc l r,
    HasDerivWithinAt (fun q => u q y) (ut s y) (Icc a T) s ∧
    HasDerivAt (u s) (ux s y) y ∧ HasDerivAt (ux s) (uxx s y) y

/-- `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` in absolute values on the
unordered interval, with the bound on the derivative throughout that interval. -/
private theorem sub_estimate {x y C : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ z ∈ uIcc x y, HasDerivWithinAt f (g z) (uIcc x y) z)
    (hb : ∀ z ∈ uIcc x y, |g z| ≤ C) : |f y - f x| ≤ C * |y - x| := by
  simpa only [Real.norm_eq_abs] using (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun z hz => (Real.norm_eq_abs _).le.trans (hb z hz)) left_mem_uIcc right_mem_uIcc

private theorem space_estimate {x y ε : ℝ} {f g h : ℝ → ℝ}
    (he : 0 ≤ ε) (hd : ∀ z ∈ uIcc x y, HasDerivAt f (g z) z ∧ HasDerivAt g (h z) z)
    (hb : ∀ z ∈ uIcc x y, |h z - h x| ≤ ε) :
    |f y - f x - g x * (y - x) - h x / 2 * (y - x) ^ 2| ≤ ε * (y - x) ^ 2 := by
  let R (z : ℝ) := f z - g x * (z - x) - h x / 2 * (z - x) ^ 2
  let G (z : ℝ) := g z - h x * (z - x)
  have dg (z) (hz : z ∈ uIcc x y) : HasDerivAt G (h z - h x) z := by
    simpa only [mul_one, G] using!
      (hd z hz).2.sub (((hasDerivAt_id' z).sub_const x).const_mul (h x))
  have dR (z) (hz : z ∈ uIcc x y) : HasDerivAt R (G z - G x) z := by
    have dz := (hasDerivAt_id' z).sub_const x
    convert (((hd z hz).1.sub (dz.const_mul (g x))).sub ((dz.pow 2).const_mul (h x / 2))) using 1
    simp only [G, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hG (z) (hz : z ∈ uIcc x y) : |G z - G x| ≤ ε * |y - x| := by
    have hsub : uIcc x z ⊆ uIcc x y := uIcc_subset_uIcc left_mem_uIcc hz
    exact (sub_estimate (f := G) (g := fun q => h q - h x)
      (fun q hq => (dg q (hsub hq)).hasDerivWithinAt) (fun q hq => hb q (hsub hq))).trans
      (mul_le_mul_of_nonneg_left (by
        rw [← Real.dist_eq, ← Real.dist_eq, dist_comm z, dist_comm y]
        exact Real.dist_left_le_of_mem_uIcc hz) he)
  have hr := sub_estimate (f := R) (g := fun q => G q - G x)
    (fun q hq => (dR q hq).hasDerivWithinAt) hG
  rw [mul_assoc, ← sq, sq_abs] at hr
  convert hr using 2
  unfold R
  ring

private theorem time_estimate {s t x ε : ℝ} {f g : ℝ → ℝ}
    (hst : s ≤ t) (hd : ∀ z ∈ Icc s t, HasDerivWithinAt f (g z) (Icc s t) z)
    (hb : ∀ z ∈ Icc s t, |g z - x| ≤ ε) :
    |f t - f s - x * (t - s)| ≤ ε * (t - s) := by
  have h : |(f t - x * (t - s)) - (f s - x * (s - s))| ≤ ε * |t - s| := by
    refine sub_estimate (f := fun q => f q - x * (q - s)) (g := fun q => g q - x) ?_ ?_
    · rw [uIcc_of_le hst]
      intro z hz
      simpa only [mul_one] using! (hd z hz).sub
        ((((hasDerivAt_id' z).sub_const s).const_mul x).hasDerivWithinAt)
    · rwa [uIcc_of_le hst]
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
  convert h using 2
  ring

private theorem combine_estimates {M ε h d v σ A E C f g L R : ℝ} (hh : 0 ≤ h)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hm : 0 ≤ M) (hf : |f| ≤ M) (hg : |g| ≤ M)
    (hd : |d| ≤ ε) (hv : |σ * v| ≤ ε) (hb : |d - σ * v| ≤ M * h)
    (hb' : |d - σ * v - C * h| ≤ ε * h)
    (ht : |A - E - L * h| ≤ ε * h) (hx : |E - R - f * d - g / 2 * d ^ 2| ≤ ε * d ^ 2) :
    |A - R - σ * f * v - ((L + f * C) * h + σ ^ 2 / 2 * g * v ^ 2)| ≤
      ε * (1 + 3 * M + M ^ 2 + σ ^ 2) * (h + v ^ 2) := by
  have hq : |d ^ 2 - (σ * v) ^ 2| ≤ M * h * (2 * ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    exact mul_le_mul hb ((abs_add_le ..).trans (by linarith)) (abs_nonneg _) (by positivity)
  have hd' : d ^ 2 ≤ σ ^ 2 * v ^ 2 + 2 * M * h := by
    have h := hq.trans (mul_le_mul_of_nonneg_left
      (show 2 * ε ≤ 2 by linarith) (mul_nonneg hm hh))
    rw [mul_pow] at h
    linarith [(abs_le.mp h).2]
  have hf' : |f * (d - σ * v - C * h)| ≤ M * (ε * h) := by
    rw [abs_mul]
    exact mul_le_mul hf hb' (abs_nonneg _) hm
  have hg' : |g / 2 * (d ^ 2 - (σ * v) ^ 2)| ≤ M / 2 * (M * h * (2 * ε)) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (by linarith) hq (abs_nonneg _) (by positivity)
  have heq : A - R - σ * f * v - ((L + f * C) * h + σ ^ 2 / 2 * g * v ^ 2) =
      (A - E - L * h) + (E - R - f * d - g / 2 * d ^ 2) +
        f * (d - σ * v - C * h) + g / 2 * (d ^ 2 - (σ * v) ^ 2) := by ring
  rw [heq]
  apply (abs_add_le ..).trans
  apply (add_le_add (abs_add_le ..) hg').trans
  apply (add_le_add (add_le_add (abs_add_le ..) hf') le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add ht (hx.trans
    (mul_le_mul_of_nonneg_left hd' he))) le_rfl) le_rfl).trans
  have h₁ : 0 ≤ ε * σ ^ 2 * h := by positivity
  have h₂ : 0 ≤ ε * (1 + 3 * M + M ^ 2) * v ^ 2 := by positivity
  linarith only [h₁, h₂]

private theorem drift_estimate {s t M ε : ℝ} (h : Driven T a σ Y W B)
    (hs : s ∈ Icc a (T : ℝ)) (ht : t ∈ Icc s (T : ℝ))
    (hm : ∀ p ∈ Icc s t, |B p| ≤ M) (he : ∀ p ∈ Icc s t, |B p - B s| ≤ ε) :
    |Y t - Y s - σ * (W t - W s)| ≤ M * (t - s) ∧
      |Y t - Y s - σ * (W t - W s) - B s * (t - s)| ≤ ε * (t - s) := by
  rw [h.increment _ hs _ ht, add_sub_cancel_left]
  have H {g : ℝ → ℝ} {C : ℝ} (hC : ∀ p ∈ Icc s t, |g p| ≤ C) :
      |∫ p in s..t, g p| ≤ C * (t - s) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr ht.1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht.1]
    exact fun _ hp => (Real.norm_eq_abs _).le.trans (hC _ (Ioc_subset_Icc_self hp))
  refine ⟨H hm, ?_⟩
  have he' := H (g := fun p => B p - B s) he
  rwa [intervalIntegral.integral_sub (h.drift.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm _ (B s)] at he'

private theorem uniform_step {E : Type*} [PseudoMetricSpace E] {K : Set E} {f : E → ℝ}
    (hc : IsCompact K) (hf : ContinuousOn f K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → |f x - f y| ≤ ε := by
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf)
    ε he
  refine ⟨δ, hd, fun x hx y hy hxy => ?_⟩
  simpa only [Real.dist_eq] using (hδ x hx y hy hxy).le

private def residual (T : ℝ≥0) (Y W B : ℝ → ℝ) (σ : ℝ) (u ut ux uxx : ℝ → ℝ → ℝ)
    (j k : ℕ) : ℝ :=
  let s := mesh T j k
  let t := mesh T j (k + 1)
  u t (Y t) - u s (Y s) - σ * ux s (Y s) * jump T W j k -
    ((ut s (Y s) + ux s (Y s) * B s) * spacing T j + σ ^ 2 / 2 * uxx s (Y s) * jump T W j k ^ 2)

private theorem adjacent_close {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k : ℕ, k + 1 ≤ 2 ^ j → dist (f (mesh T j (k + 1))) (f (mesh T j k)) < ε := by
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hf.continuousOn) ε he
  filter_upwards [(spacing_tendsto T).eventually_lt_const hd] with j hj k hk
  apply hδ _ (mesh_mem T hk) _ (mesh_mem T (Nat.le_of_succ_le hk))
  rw [Real.dist_eq, mesh_succ, add_sub_cancel_left, abs_of_nonneg (by unfold spacing; positivity)]
  exact hj

private theorem residual_bound (h : Driven T a σ Y W B) (hu : TestField a T l r u ut ux uxx)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hy : ∀ s ∈ Icc a b, Y s ∈ Ioo l r) :
    ∃ C > 0, ∀ ε > 0, ε ≤ 1 → ∀ᶠ j in atTop, ∀ k ∈ cells T j a b,
      |residual T Y W B σ u ut ux uxx j k| ≤ ε * C * (spacing T j + jump T W j k ^ 2) := by
  let K := Icc a (T : ℝ) ×ˢ Icc l r
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hu.space.abs.add hu.second.abs).add ((h.drift.comp continuous_fst).abs.continuousOn))
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := a) (b := (T : ℝ))).exists_bound_of_continuousOn
    h.drift.continuousOn
  let L := max 0 (max M N)
  have hL : 0 ≤ L := le_max_left ..
  have hL₁ : M ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hL₂ : N ≤ L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨1 + 3 * L + L ^ 2 + σ ^ 2, by positivity, ?_⟩
  intro ε he he'
  obtain ⟨δ₁, hd₁, h₁⟩ := uniform_step hK hu.time he
  obtain ⟨δ₂, hd₂, h₂⟩ := uniform_step hK hu.second he
  obtain ⟨δ₃, hd₃, h₃⟩ := uniform_step (isCompact_Icc (a := a) (b := (T : ℝ)))
    h.drift.continuousOn he
  have hcut := (h.path.continuousAt.tendsto.comp (cut_tendsto T ⟨ha.trans hab, hb⟩)).eventually
    (isOpen_Ioo.mem_nhds (hy b ⟨hab, le_rfl⟩))
  filter_upwards [hcut, adjacent_close h.path T (lt_min he (lt_min hd₁ hd₂)),
    adjacent_close (h.noise.const_mul σ) T he,
    (spacing_tendsto T).eventually_lt_const (lt_min hd₁ hd₃)] with j hj hyj hwj hsj k hk
  let s := mesh T j k
  let t := mesh T j (k + 1)
  have hs : s ∈ Icc a b := ⟨((mem_cells hab hb).mp hk).1, ((mem_cells hab hb).mp hk).2.le⟩
  have hs' : s ∈ Icc a (T : ℝ) := ⟨hs.1, hs.2.trans hb⟩
  have ht : t ∈ Icc s (T : ℝ) := ⟨mesh_mono T j (Nat.le_succ k), (mesh_mem T (cell_le hk)).2⟩
  have ht' : t ∈ Icc a (T : ℝ) := ⟨hs.1.trans ht.1, ht.2⟩
  have htY : Y t ∈ Icc l r := by
    rcases eq_or_lt_of_le (show k + 1 ≤ cut T j b from (Finset.mem_Ico.mp hk).2) with e|e
    · exact mem_Icc_of_Ioo (by change Y (mesh T j (k + 1)) ∈ Ioo l r; rw [e]; exact hj)
    · exact mem_Icc_of_Ioo (hy t ⟨ht'.1, ((lt_cut_iff T j _ hb).mp e).le⟩)
  have hsY := mem_Icc_of_Ioo (hy _ hs)
  have hst : t - s = spacing T j := by unfold s t; rw [mesh_succ, add_sub_cancel_left]
  have hts : dist t s < min δ₁ δ₃ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1), hst]
    exact hsj
  have hys : dist (Y t) (Y s) < min ε (min δ₁ δ₂) := hyj k (cell_le hk)
  have hws : |σ * (W t - W s)| ≤ ε := by
    rw [mul_sub, ← Real.dist_eq]
    exact (hwj k (cell_le hk)).le
  have hsub : Icc s t ⊆ Icc a (T : ℝ) := Icc_subset_Icc hs.1 ht.2
  have htm (p) (hp : p ∈ Icc s t) : dist p s ≤ dist t s := by
    rw [dist_comm p, dist_comm t]
    exact Real.dist_left_le_of_mem_uIcc (Icc_subset_uIcc hp)
  have hd := drift_estimate h hs' ht
    (fun p hp => (Real.norm_eq_abs _).symm.le.trans ((hN p (hsub hp)).trans hL₂))
    (fun p hp => h₃ p (hsub hp) s hs' ((htm p hp).trans_lt (lt_min_iff.mp hts).2))
  have hu' := time_estimate (f := fun p => u p (Y t)) (g := fun p => ut p (Y t))
    (x := ut s (Y s)) ht.1 (fun p hp => (hu.deriv p (hsub hp) _ htY).1.mono hsub)
    (fun p hp => h₁ (p, Y t) ⟨hsub hp, htY⟩ (s, Y s) ⟨hs', hsY⟩ (by
      rw [Prod.dist_eq]
      exact max_lt ((htm p hp).trans_lt (lt_min_iff.mp hts).1)
        (lt_min_iff.mp (lt_min_iff.mp hys).2).1))
  have hspace := space_estimate (f := u s) (g := ux s) (h := uxx s) (x := Y s) (y := Y t)
    he.le (fun z hz => (hu.deriv s hs' z (uIcc_subset_Icc hsY htY hz)).2) (fun z hz =>
      h₂ (s, z) ⟨hs', uIcc_subset_Icc hsY htY hz⟩ (s, Y s) ⟨hs', hsY⟩ (by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hd₂, ?_⟩
        change dist z (Y s) < δ₂
        rw [dist_comm]
        apply (Real.dist_left_le_of_mem_uIcc hz).trans_lt
        rw [dist_comm]
        exact (lt_min_iff.mp (lt_min_iff.mp hys).2).2))
  have hm := (hM (s, Y s) ⟨hs', hsY⟩).trans hL₁
  simp only [Pi.add_apply, Function.uncurry_apply_pair, Function.comp_apply, Real.norm_eq_abs] at hm
  have hm' := (le_abs_self _).trans hm
  have hm₁ : |ux s (Y s)| ≤ L := by linarith [abs_nonneg (uxx s (Y s)), abs_nonneg (B s)]
  have hm₂ : |uxx s (Y s)| ≤ L := by linarith [abs_nonneg (ux s (Y s)), abs_nonneg (B s)]
  have hdy : |Y t - Y s| ≤ ε := by rw [← Real.dist_eq]; exact (lt_min_iff.mp hys).1.le
  have hres := combine_estimates (sub_nonneg.mpr ht.1) he.le he' hL hm₁ hm₂ hdy hws
    hd.1 hd.2 hu' hspace
  rw [hst] at hres
  exact hres

private theorem weighted_on (hw : HasDyadicVariation T W) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun j => ∑ k ∈ cells T j a b,
      (f (mesh T j k) * spacing T j + g (mesh T j k) * jump T W j k ^ 2)) atTop
      (𝓝 (∫ s in a..b, f s + g s)) := by
  let F := IccExtend hab ((Icc a b).domRestrict f)
  let G := IccExtend hab ((Icc a b).domRestrict g)
  have hF : Continuous F := continuous_IccExtend_iff.mpr hf.domRestrict
  have hG : Continuous G := continuous_IccExtend_iff.mpr hg.domRestrict
  have H := (cells_riemann ha hab hb hF).add (hw.weighted ha hab hb hG)
  have he : (∫ s in a..b, F s) + (∫ s in a..b, G s) = ∫ s in a..b, f s + g s := by
    rw [← intervalIntegral.integral_add (hF.intervalIntegrable ..) (hG.intervalIntegrable ..)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro s hs
    exact congrArg₂ (· + ·) (IccExtend_of_mem hab _ hs) (IccExtend_of_mem hab _ hs)
  rw [he] at H
  apply H.congr'
  filter_upwards with j
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hh := (mem_cells hab hb).mp hk
  have hx : mesh T j k ∈ Icc a b := ⟨hh.1, hh.2.le⟩
  unfold F G
  rw [IccExtend_of_mem hab _ hx, IccExtend_of_mem hab _ hx]
  rfl

private theorem residual_limit (h : Driven T a σ Y W B) (hu : TestField a T l r u ut ux uxx)
    (hw : HasDyadicVariation T W) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hy : ∀ s ∈ Icc a b, Y s ∈ Ioo l r) :
    Tendsto (fun j => ∑ k ∈ cells T j a b, residual T Y W B σ u ut ux uxx j k) atTop (𝓝 0) := by
  obtain ⟨C, hc, hC⟩ := residual_bound h hu ha hab hb hy
  let R := ∫ _s in a..b, (1 : ℝ) + 1
  have hq : Tendsto (fun j => ∑ k ∈ cells T j a b, (spacing T j + jump T W j k ^ 2))
      atTop (𝓝 R) := by
    simpa only [one_mul] using weighted_on hw ha hab hb (continuousOn_const (c := (1 : ℝ)))
      (continuousOn_const (c := (1 : ℝ)))
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := min 1 (ε / (C * (|R| + 1)))
  have hd : 0 < δ := lt_min one_pos (by positivity)
  have hd' : δ * C * (|R| + 1) ≤ ε := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < C * (|R| + 1))).mp (min_le_right ..)
  filter_upwards [hC δ hd (min_le_left ..), hq.eventually_lt_const
    (show R < |R| + 1 from (le_abs_self R).trans_lt (lt_add_one _))] with j hj hq'
  rw [Real.dist_eq, sub_zero]
  exact (Finset.abs_sum_le_sum_abs ..).trans_lt ((Finset.sum_le_sum hj).trans_lt (by
    rw [← Finset.mul_sum]
    exact (mul_lt_mul_of_pos_left hq' (mul_pos hd hc)).trans_le hd'))

private theorem endpoint_limit (h : Driven T a σ Y W B) (hu : TestField a T l r u ut ux uxx)
    {s : ℝ} (hs : s ∈ Icc a (T : ℝ)) (ha : 0 ≤ a) (hy : Y s ∈ Ioo l r) :
    Tendsto (fun j => u (mesh T j (cut T j s)) (Y (mesh T j (cut T j s)))) atTop
      (𝓝 (u s (Y s))) := by
  have hs' : s ∈ Icc (0 : ℝ) T := ⟨ha.trans hs.1, hs.2⟩
  have ht := cut_tendsto T hs'
  have hy' := (h.path.tendsto s).comp ht
  apply (hu.value (s, Y s) ⟨hs, mem_Icc_of_Ioo hy⟩).tendsto.comp
    (f := fun j => (mesh T j (cut T j s), Y (mesh T j (cut T j s))))
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds hy', ?_⟩
  filter_upwards [hy'.eventually (isOpen_Ioo.mem_nhds hy)] with j hj
  exact ⟨⟨hs.1.trans (cut_spec T j hs').1, (mesh_mem T (cut_le T j s)).2⟩, mem_Icc_of_Ioo hj⟩

/-- For a path driven by `σ W` and drift `B` with the stated dyadic quadratic variation
of `W`, and a test field on a closed rectangle, the left sums of `σ uₓ` against the
noise increments converge to the change in the field minus the integrated generator.
The path must stay in the open spatial interval through `b`, where `0 ≤ a ≤ b ≤ T`.
The sum uses every cell whose left endpoint belongs to `[a,b)`. -/
theorem Driven.chain_rule (h : Driven T a σ Y W B) (hu : TestField a T l r u ut ux uxx)
    (hw : HasDyadicVariation T W) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hy : ∀ s ∈ Icc a b, Y s ∈ Ioo l r) :
    Tendsto (fun j => ∑ k ∈ cells T j a b,
      σ * ux (mesh T j k) (Y (mesh T j k)) * jump T W j k) atTop
      (𝓝 (u b (Y b) - u a (Y a) -
        ∫ s in a..b, ut s (Y s) + ux s (Y s) * B s + σ ^ 2 / 2 * uxx s (Y s))) := by
  have hcomp {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc a T ×ˢ Icc l r)) :
      ContinuousOn (fun s => f s (Y s)) (Icc a b) :=
    hf.comp (f := fun s => (s, Y s)) (continuous_id.prodMk h.path).continuousOn
      (fun s hs => ⟨⟨hs.1, hs.2.trans hb⟩, mem_Icc_of_Ioo (hy s hs)⟩)
  have hq := weighted_on hw ha hab hb ((hcomp hu.time).add ((hcomp hu.space).mul
    h.drift.continuousOn)) ((hcomp hu.second).const_mul (σ ^ 2 / 2))
  have he := (endpoint_limit h hu ⟨hab, hb⟩ ha (hy b ⟨hab, le_rfl⟩)).sub
    (endpoint_limit h hu ⟨le_rfl, hab.trans hb⟩ ha (hy a ⟨le_rfl, hab⟩))
  have H := (he.sub hq).sub (residual_limit h hu hw ha hab hb hy)
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards with j
  rw [← cells_telescope hab hb j (fun k => u (mesh T j k) (Y (mesh T j k))),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [residual, Pi.add_apply, Pi.mul_apply]
  ring

end

end Domains.Biology.CancerGenomics.DetectionDelay
