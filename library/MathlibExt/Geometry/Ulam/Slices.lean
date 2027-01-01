/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Meridian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Section moments of the meridian

Compare the two moments of a cut with those of the unit sphere. On each wing, the
endpoint parameter runs over the whole fixed interval: the square root in the integrand
already vanishes beyond the cut. The core difference then cancels the wing difference.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

local notation "Pair" => ℝ × ℝ
local notation "u₀" => (1 / 10 : ℝ)
local notation "r₀" => (√(1 / 10 : ℝ))

private def cutPair (n : ℕ) (e u : ℝ) (f : ℝ → ℝ) (x : ℝ) : Pair :=
  sectionPair n (x + e * bumpOffset.shift u) (f x - bumpOffset.height 1 e u x)

private def sphereHeight (x : ℝ) : ℝ := 1 - x ^ 2

private lemma continuous_cutPair {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (n : ℕ) (e u : ℝ) : ContinuousOn (cutPair n e u f) s := by
  unfold cutPair sectionPair Offset.height
  fun_prop

private lemma cutPair_core (n : ℕ) (e u x : ℝ) :
    cutPair n e u sphereHeight x =
      sectionPair n (x + e * bumpOffset.shift u) (bumpOffset.coreGap id u e x) := by
  unfold cutPair sphereHeight Offset.height Offset.coreGap
  simp only [id_eq]
  congr 1
  ring

private lemma height_diff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (e x : ℝ) :
    bumpOffset.height 1 e v x - bumpOffset.height 1 e u x =
      (u - v) * bumpOffset.factor id u v e x := by
  unfold Offset.height Offset.factor
  simp only [id_eq]
  by_cases he : e = 0
  · rw [he]
    field_simp
    ring
  have h := gap_eq bumpOffset.smooth_linear bumpOffset.smooth_square hu hv (x / e)
  unfold gapFactor at h
  field_simp at h ⊢
  linear_combination h

private lemma cutPair_wing {n : ℕ} {e u v x : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Icc u₀ 1) (he : f x = bumpOffset.height 1 e v x)
    (hpos : ∀ t ∈ Icc u₀ 1, 0 < bumpOffset.factor id t v e x) :
    cutPair n e u f x = √(u - v) ^ n • bumpOffset.column n id u v e x := by
  have hv0 := lt_of_lt_of_le (by norm_num : 0 < u₀) hv.1
  have h : √(f x - bumpOffset.height 1 e u x) =
      √(u - v) * √(bumpOffset.factor id u v e x) := by
    rw [he]
    rcases le_total u₀ u with hau|hau
    · rw [height_diff hu.1 hv0, mul_comm (u - v), Real.sqrt_mul (hpos u ⟨hau, hu.2⟩).le,
        mul_comm]
    have h1 : bumpOffset.height 1 e v x ≤ bumpOffset.height 1 e u₀ x := by
      rw [← sub_nonpos, height_diff (by norm_num : 0 < u₀) hv0]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.1) (hpos u₀ (by norm_num)).le
    have h2 : bumpOffset.height 1 e u₀ x ≤ bumpOffset.height 1 e u x := by
      obtain ⟨hl, hq, _⟩ := bumpOffset.zero u (by linarith)
      obtain ⟨hl', hq', _⟩ := bumpOffset.zero u₀ (by norm_num)
      simp only [Offset.height, hl, hq, hl', hq', mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (one_div_le_one_div_of_le hu.1 hau) le_rfl)
        (sq_nonneg x)
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (h1.trans h2)),
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hau.trans hv.1)), zero_mul]
  unfold cutPair Offset.column sectionPair
  simp only [h, id_eq, mul_pow, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

private lemma integral_split {f : ℝ → ℝ} {l r : ℝ} (hl : r₀ ≤ l) (hr : r₀ ≤ r)
    (hf : ContinuousOn f (Icc (-l) r)) (n : ℕ) (e u : ℝ) :
    (∫ x in -l..r, cutPair n e u f x) = (∫ x in -r₀..r₀, cutPair n e u f x) +
      ((∫ x in r₀..r, cutPair n e u f x) + ∫ x in r₀..l, cutPair n e u f (-x)) := by
  have hc := continuous_cutPair hf n e u
  have h0 := neg_le_self (Real.sqrt_nonneg u₀)
  have h1 := neg_le_neg hl
  have hi {s t : ℝ} (hs : -l ≤ s) (hst : s ≤ t) (ht : t ≤ r) :
      IntervalIntegrable (cutPair n e u f) volume s t :=
    (hc.mono (by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht :
      uIcc s t ⊆ Icc (-l) r)).intervalIntegrable
  rw [intervalIntegral.integral_comp_neg (cutPair n e u f),
    ← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl h1 (h0.trans hr))
      (hi h1 (h0.trans hr) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hi h1 h0 hr) (hi (h1.trans h0) hr le_rfl)]
  abel

private lemma wing_substitution {n : ℕ} {e u : ℝ} {X V f : ℝ → ℝ} (σ : ℝ)
    (hc : Continuous (distanceAt X)) (hs : ContinuousOn (speedAt V) (Icc u₀ 1))
    (hd : ∀ t ∈ Ioo u₀ 1, HasDerivAt (distanceAt X) (speedAt V t) t)
    (hp : ∀ t ∈ Ioo u₀ 1, 0 < speedAt V t) (hx : distanceAt X u₀ = r₀)
    (he : ∀ t ∈ Icc u₀ 1, cutPair n e u f (σ * distanceAt X t) =
      √(u - t) ^ n • bumpOffset.column n id u t e (σ * distanceAt X t)) :
    let g (t : ℝ) := speedAt V t • (√(u - t) ^ n •
      bumpOffset.column n id u t e (σ * distanceAt X t))
    IntervalIntegrable g volume u₀ 1 ∧
      (∫ x in r₀..distanceAt X 1, cutPair n e u f (σ * x)) = ∫ t in u₀..1, g t := by
  have h01 : u₀ ≤ 1 := by norm_num
  have hdn : ContinuousOn (fun t => bumpOffset.column n id u t e (σ * distanceAt X t))
      (Icc u₀ 1) := by
    have h1 := (smooth_meanSlope bumpOffset.smooth_linear).continuous
    have h2 := (smooth_meanSlope bumpOffset.smooth_square).continuous
    unfold Offset.column Offset.factor sectionPair
    by_cases h : u = 0
    · simp only [h, id_eq, zero_mul, div_zero]
      fun_prop
    · simp only [id_eq]
      have hne : ∀ t ∈ Icc u₀ 1, u * t ≠ 0 := fun t ht =>
        mul_ne_zero h (ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < u₀) ht.1))
      fun_prop (disch := exact hne)
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h01]
    exact hs.smul ((by fun_prop : ContinuousOn (fun t => √(u - t) ^ n) (Icc u₀ 1)).smul hdn)
  · have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := u₀) (b := 1) (g := fun x => cutPair n e u f (σ * x)) (f' := speedAt V)
      hc.continuousOn (by rwa [min_eq_left h01, max_eq_right h01])
      (by rw [min_eq_left h01, max_eq_right h01]; exact fun t ht => (hp t ht).le)
    rw [hx] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h01] at ht
    exact congrArg (fun p : Pair => speedAt V t • p) (he t ht)

private def wingPair (n : ℕ) (e u : ℝ) (X V : ℝ → Pair) (v : ℝ) : Pair :=
  √(u - v) ^ n • bumpOffset.wings n id u v e (X v) (V v)

private def sidePair (n : ℕ) (e u σ : ℝ) (X V : ℝ → ℝ) (t : ℝ) :=
  speedAt V t • (√(u - t) ^ n • bumpOffset.column n id u t e (σ * distanceAt X t))

private lemma add_sides (n : ℕ) (e u : ℝ) (X V : ℝ → Pair) :
    wingPair n e u X V = sidePair n e u 1 (fun t => (X t).1) (fun t => (V t).1) +
      sidePair n e u (-1) (fun t => (X t).2) (fun t => (V t).2) := by
  funext v
  simp only [wingPair, sidePair, Offset.wings, speedAt, distanceAt, Pi.add_apply,
    one_mul, neg_one_mul, id_eq, smul_add]
  exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)

private lemma wing_sphere {n : ℕ} {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (wingPair n 0 u 0 0) volume u₀ 1 ∧
    (∫ x in r₀..1, cutPair n 0 u sphereHeight x) +
      (∫ x in r₀..1, cutPair n 0 u sphereHeight (-x)) = ∫ v in u₀..1, wingPair n 0 u 0 0 v := by
  have hx : Continuous (distanceAt 0) := by unfold distanceAt; fun_prop
  have hs : ContinuousOn (speedAt 0) (Icc u₀ 1) := by
    unfold speedAt
    fun_prop (disch := intro v hv; exact (mul_pos (by norm_num : (0 : ℝ) < 2)
      (Real.sqrt_pos_of_pos ((by norm_num : 0 < u₀).trans_le hv.1))).ne')
  have hd (t : ℝ) (ht : t ∈ Ioo u₀ 1) : HasDerivAt (distanceAt 0) (speedAt 0 t) t := by
    unfold distanceAt speedAt
    simpa only [Pi.zero_apply, add_zero] using
      Real.hasDerivAt_sqrt ((by norm_num : 0 < u₀).trans ht.1).ne'
  have hp (t : ℝ) (ht : t ∈ Ioo u₀ 1) : 0 < speedAt 0 t := by
    have := (by norm_num : 0 < u₀).trans ht.1
    simp only [speedAt, Pi.zero_apply, add_zero]
    positivity
  have hh (σ : ℝ) (hσ : σ ^ 2 = 1) (v : ℝ) (hv : v ∈ Icc u₀ 1) :
      cutPair n 0 u sphereHeight (σ * distanceAt 0 v) = √(u - v) ^ n •
        bumpOffset.column n id u v 0 (σ * distanceAt 0 v) := by
    have hv0 := (by norm_num : 0 < u₀).trans_le hv.1
    apply cutPair_wing hu hv
    · simp only [distanceAt, Pi.zero_apply, add_zero, sphereHeight, Offset.height, mul_pow,
        hσ, Real.sq_sqrt hv0.le]
      field_simp
      ring
    · intro t ht
      have ht0 := (by norm_num : 0 < u₀).trans_le ht.1
      simp only [distanceAt, Pi.zero_apply, add_zero, Offset.factor, mul_pow, hσ,
        Real.sq_sqrt hv0.le, mul_zero, zero_mul, sub_zero, id_eq, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      positivity
  have ha : distanceAt 0 u₀ = r₀ := by simp [distanceAt]
  obtain ⟨ip, ep⟩ := wing_substitution 1 hx hs hd hp ha (hh 1 (by norm_num))
  obtain ⟨im, em⟩ := wing_substitution (-1) hx hs hd hp ha (hh (-1) (by norm_num))
  rw [add_sides]
  refine ⟨ip.add im, ?_⟩
  have hend : distanceAt 0 1 = 1 := by simp [distanceAt]
  simp only [hend, one_mul] at ep
  simp only [hend, neg_one_mul] at em
  rw [ep, em]
  simp only [Pi.add_apply, sidePair, one_mul, neg_one_mul]
  simpa only [one_mul, neg_one_mul] using! (intervalIntegral.integral_add ip im).symm

namespace Meridian

variable {n : ℕ} (m : Meridian n)

private lemma wing_body {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (wingPair n m.e u m.X m.V) volume u₀ 1 ∧
    (∫ x in r₀..m.R, cutPair n m.e u m.F x) +
      (∫ x in r₀..m.L, cutPair n m.e u m.F (-x)) = ∫ v in u₀..1, wingPair n m.e u m.X m.V v := by
  obtain ⟨ip, ep⟩ := wing_substitution (n := n) (e := m.e) (u := u) (f := m.F) 1
    m.pos.continuous m.pos.speed m.pos.derivative m.pos.positive m.pos.start (by
      intro t ht
      rw [one_mul]
      apply cutPair_wing hu ht
      · have he := m.pos.increasing.monotoneOn (left_mem_Icc.mpr (by norm_num)) ht ht.1
        rw [m.pos.start] at he
        exact (m.on_right he).trans (m.pos.graph t ht)
      · exact fun s hs => (by norm_num : 0 < u₀).trans (m.factors s hs t ht).1)
  obtain ⟨im, em⟩ := wing_substitution (n := n) (e := m.e) (u := u) (f := m.F) (-1)
    m.neg.continuous m.neg.speed m.neg.derivative m.neg.positive m.neg.start (by
      intro t ht
      rw [neg_one_mul]
      apply cutPair_wing hu ht
      · have he := m.neg.increasing.monotoneOn (left_mem_Icc.mpr (by norm_num)) ht ht.1
        rw [m.neg.start] at he
        rw [m.on_left (neg_le_neg he), neg_neg, m.neg.graph t ht, Offset.height, Offset.height]
        ring
      · exact fun s hs => (by norm_num : 0 < u₀).trans (m.factors s hs t ht).2)
  rw [add_sides]
  refine ⟨ip.add im, ?_⟩
  simp only [one_mul] at ep
  simp only [neg_one_mul] at em
  unfold L R
  rw [ep, em]
  simp only [Pi.add_apply, sidePair, one_mul, neg_one_mul]
  simpa only [one_mul, neg_one_mul] using! (intervalIntegral.integral_add ip im).symm

private lemma core_difference (u : ℝ) :
    (∫ x in -r₀..r₀, cutPair n 0 u sphereHeight x) - (∫ x in -r₀..r₀, cutPair n m.e u m.F x) =
      bumpOffset.core n id (u, m.e) := by
  have hs : uIcc (-r₀) r₀ = Icc (-r₀) r₀ := uIcc_of_le (neg_le_self (Real.sqrt_nonneg _))
  have h1 : ContinuousOn sphereHeight (uIcc (-r₀) r₀) := by unfold sphereHeight; fun_prop
  have h2 : ContinuousOn m.F (uIcc (-r₀) r₀) := by
    rw [hs]
    exact m.continuousOn.mono (Icc_subset_Icc (neg_le_neg m.neg.beyond.le) m.pos.beyond.le)
  rw [← intervalIntegral.integral_sub (continuous_cutPair h1 n 0 u).intervalIntegrable
    (continuous_cutPair h2 n m.e u).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [hs] at hx
  have he : cutPair n m.e u m.F x = cutPair n m.e u sphereHeight x := by
    unfold cutPair sphereHeight
    rw [m.on_core hx]
  simp only [he, cutPair_core, zero_mul, add_zero, id_eq]

private lemma extended_moments (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ v in u₀..1, √(u - v) ^ n • bumpOffset.changeKernel n id (u, v, m.e, m.X v, m.V v)) =
      bumpOffset.core n id (u, m.e) := by
  let f (v : ℝ) := √(u - v) ^ n • bumpOffset.changeKernel n id (u, v, m.e, m.X v, m.V v)
  have hzero (v : ℝ) (hv : u ≤ v) : f v = 0 := by
    simp [f, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hv), zero_pow hn.ne']
  change (∫ v in u₀..1, f v) = _
  rcases le_total u₀ u with hu'|hu'
  · have h : (∫ v in Ioc u₀ u, f v ∂volume.restrict (Ioc u₀ 1)) =
        ∫ v in Ioc u₀ 1, f v := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv hn'
      exact hzero _ (le_of_not_ge fun h => hn' ⟨hv.1, h⟩)
    rw [Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hu.2)] at h
    rw [intervalIntegral.integral_of_le (by norm_num : u₀ ≤ 1), ← h,
      ← intervalIntegral.integral_of_le hu']
    exact m.moments u ⟨hu', hu.2⟩
  · have h : (∫ v in u₀..1, f v) = ∫ _ in u₀..1, (0 : Pair) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num : u₀ ≤ 1)] at hv
      exact hzero v (hu'.trans hv.1)
    obtain ⟨hl, hq, hs⟩ := bumpOffset.zero u (by linarith)
    rw [h]
    simp [Offset.core, Offset.coreGap, hl, hq, hs]

private lemma equal_ball (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ x in -m.L..m.R, cutPair n m.e u m.F x) =
      ∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x := by
  have hs : r₀ ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  rw [integral_split (l := m.L) (r := m.R) m.neg.beyond.le m.pos.beyond.le m.continuousOn,
    integral_split hs hs (show ContinuousOn sphereHeight (Icc (-1 : ℝ) 1) by
      unfold sphereHeight; fun_prop), (m.wing_body hu).2, (wing_sphere (n := n) hu).2]
  have h := m.extended_moments hn hu
  have he : (∫ v in u₀..1, wingPair n m.e u m.X m.V v) -
      (∫ v in u₀..1, wingPair n 0 u 0 0 v) = bumpOffset.core n id (u, m.e) := by
    rw [← intervalIntegral.integral_sub (m.wing_body hu).1 (wing_sphere (n := n) hu).1, ← h]
    apply intervalIntegral.integral_congr
    intro v _
    simp only [wingPair, Offset.changeKernel, Pi.zero_apply, smul_sub]
  rw [← m.core_difference u] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

end Meridian

/-- Second axial moment integral of the unit ball after removing the volume factor
of the transverse unit ball. -/
def momentConstant (n : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, t ^ 2 * √(1 - t ^ 2) ^ n

private lemma ball_moments {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x) = (0, √u ^ 3 * momentConstant n) := by
  have hc : ContinuousOn sphereHeight (uIcc (-1 : ℝ) 1) := by unfold sphereHeight; fun_prop
  have hi := (continuous_cutPair hc n 0 u).intervalIntegrable (μ := volume)
  have he (x : ℝ) : cutPair n 0 u sphereHeight x = sectionPair n x (1 - x ^ 2 / u) := by
    rw [cutPair_core]
    simp [Offset.coreGap]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x) = 0
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    let f (x : ℝ) := x * √(1 - x ^ 2 / u) ^ n
    simp_rw [he]
    change (∫ x in (-1 : ℝ)..1, f x) = 0
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
    have hf : (fun x => f (-x)) = fun x => -f x := by funext x; simp [f]
    rw [hf, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    let f (x : ℝ) := x ^ 2 * √(1 - x ^ 2 / u) ^ n
    simp_rw [he]
    change (∫ x in (-1 : ℝ)..1, f x) = √u ^ 3 * momentConstant n
    have hsub : Function.support f ⊆ Ioc (-√u) √u := by
      intro x hx
      have hlt : x ^ 2 < u := by
        by_contra! h
        have h1 := sub_nonpos.mpr ((one_le_div hu.1).mpr h)
        exact hx (by simp [f, Real.sqrt_eq_zero_of_nonpos h1, zero_pow hn.ne'])
      exact ⟨neg_lt.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact hlt)),
        (Real.lt_sqrt_of_sq_lt hlt).le⟩
    have h1 := Real.sqrt_le_one.mpr hu.2
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) f √u
    rw [mul_neg_one, mul_one, intervalIntegral.integral_eq_integral_of_support_subset hsub] at h
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      (hsub.trans (Ioc_subset_Ioc (neg_le_neg h1) h1)), ← h]
    have hs (t : ℝ) : f (√u * t) = √u ^ 2 * (t ^ 2 * √(1 - t ^ 2) ^ n) := by
      unfold f
      rw [mul_pow, Real.sq_sqrt hu.1.le, mul_div_cancel_left₀ (t ^ 2) hu.1.ne']
      ring
    simp_rw [hs]
    rw [intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc, ← pow_succ']
    rfl

/-- For `n > 0` and `s ≥ 0`, integrate `sectionPair` against the axial coordinate `dx`,
without the transverse unit-ball volume or the surface Jacobian. The shifted first moment
is zero and the second is `momentConstant n / √(1 + s ^ 2) ^ 3`. -/
theorem Meridian.section_moments {n : ℕ} (m : Meridian n) (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in -m.L..m.R, sectionPair n (x + deriv (intercept m.e) s)
      (m.F x - (s * x + intercept m.e s) ^ 2)) =
    (0, momentConstant n / (√(1 + s ^ 2)) ^ 3) := by
  have hu : cutParam s ∈ Ioc (0 : ℝ) 1 := by
    unfold cutParam
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])⟩
  obtain ⟨hd, hl, hq⟩ := intercept_data m.e hs
  have hv : √(cutParam s) ^ 3 * momentConstant n = momentConstant n / √(1 + s ^ 2) ^ 3 := by
    rw [cutParam, Real.sqrt_inv, inv_pow, div_eq_mul_inv, mul_comm]
  rw [← hv, ← ball_moments hn hu, ← m.equal_ball hn hu, hd.deriv]
  apply intervalIntegral.integral_congr
  intro x _
  have he : bumpOffset.height 1 m.e (cutParam s) x = (s * x + intercept m.e s) ^ 2 := by
    rw [Offset.height, hq, show 1 / cutParam s - 1 = s ^ 2 by simp [cutParam]]
    linear_combination 2 * x * hl
  simp only [cutPair, he]

end MathlibExt.Geometry.UlamWanted.Ulam
