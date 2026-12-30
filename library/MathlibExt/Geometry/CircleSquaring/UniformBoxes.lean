/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.CircleSquaring.TorusArea
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform estimates for dyadic boxes

For almost every choice of generators the squared error integrated over base points
is eventually small, even for a sequence of changing measurable targets. For targets
admitting the two tests, a small error somewhere in every small disc suffices to
bound the original discrepancy everywhere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Real

namespace MathlibExt.Geometry.CircleSquaring

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The proportion of visits to any target belongs to the closed unit interval by
`Finset.expect_nonneg` and `Finset.expect_le`. For `L = 0` it is zero. -/
lemma avg_hit_bounds (L : ℕ) (g : Axes) (A : Set Torus) (x : Torus) :
    avg L g (hit A) x ∈ Icc (0 : ℝ) 1 := by
  have h (z) : hit A z ∈ Icc (0 : ℝ) 1 := by
    by_cases hz : z ∈ A <;> simp [hit, hz]
  by_cases hL : L = 0
  · simp [avg, hL]
  have hn : (Finset.univ : Finset (Fin 10 → Fin L)).Nonempty :=
    ⟨fun _ => ⟨0, Nat.pos_of_ne_zero hL⟩, Finset.mem_univ _⟩
  rw [avg_eq_expect]
  exact ⟨Finset.expect_nonneg fun _ _ => (h _).1, Finset.expect_le hn fun _ _ => (h _).2⟩

/-- Compare two translated visit counts by `Finset.expect_le_expect` when every
visit to the first target forces a visit to the second under the same shift. -/
private lemma avg_mono {A B : Set Torus} (L : ℕ) (g : Axes) (x y : Torus)
    (hle : ∀ z, x + z ∈ A → y + z ∈ B) :
    avg L g (hit A) x ≤ avg L g (hit B) y := by
  rw [avg_eq_expect, avg_eq_expect]
  refine Finset.expect_le_expect fun u _ => ?_
  by_cases h : x + shift g (word u) ∈ A
  · simp [hit, h, hle _ h]
  · simp only [hit, indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private lemma near_good {A : Set Torus} (hA : MeasurableSet A) (L : ℕ) (g : Axes)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 128) (he : energy L A g < ε ^ 4)
    (x : Torus) :
    ∃ d ∈ disc ε, |avg L g (hit A) (x + d) - volume.real A| < ε := by
  let F := fun y => (avg L g (hit A) y - volume.real A) ^ 2
  have hi : Integrable (fun d => F (x + d)) := by
    apply Integrable.of_bound (C := 1)
    · apply Measurable.aestronglyMeasurable
      have hm : Measurable (hit A) := measurable_one.indicator hA
      apply Measurable.pow_const
      apply Measurable.sub _ measurable_const
      apply Measurable.mul measurable_const
      exact Finset.measurable_fun_sum _ fun _ _ =>
        hm.comp ((measurable_const.add measurable_id).add measurable_const)
    · filter_upwards with d
      have hm : volume.real A ≤ 1 := measureReal_le_one
      have hn : 0 ≤ volume.real A := measureReal_nonneg
      obtain ⟨hl, hu⟩ := avg_hit_bounds L g A (x + d)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hh : |avg L g (hit A) (x + d) - volume.real A| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  by_contra! h
  have hsub : disc ε ⊆ {d | ε ^ 2 ≤ F (x + d)} :=
    fun d hd => by
      change ε ^ 2 ≤ (avg L g (hit A) (x + d) - volume.real A) ^ 2
      rw [sq_le_sq, abs_of_pos hε]
      exact h d hd
  have lo : ε ^ 2 ≤ volume.real (disc ε) := by
    rw [area_disc hε.le (by linarith)]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three])
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => sq_nonneg _)) hi (ε ^ 2)
  rw [integral_add_left_eq_self F] at hmark
  apply he.not_ge
  rw [show ε ^ 4 = ε ^ 2 * ε ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left (lo.trans (measureReal_mono hsub)) (sq_nonneg _)).trans hmark

private def radius (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ n / 128

private lemma ae_energy (A : ℕ → Set Torus) (hm : ∀ n, MeasurableSet (A n)) :
    ∀ᵐ g : Axes, ∀ᶠ n : ℕ in atTop, energy (2 ^ n) (A n) g < radius n ^ 4 := by
  let bad := fun n => {g | radius n ^ 4 ≤ energy (2 ^ n) (A n) g}
  have estimate (n : ℕ) : volume.real (bad n) ≤ 128 ^ 4 * (1 / 4 : ℝ) ^ n := by
    obtain ⟨hi, he⟩ := energy_estimate (L := 2 ^ n) (by positivity) (hm n)
    have hn : 0 ≤ᵐ[volume] energy (2 ^ n) (A n) :=
      ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _
    have h := (mul_meas_ge_le_integral_of_nonneg hn hi (radius n ^ 4)).trans he
    have hr : 0 < radius n := by unfold radius; positivity
    apply le_of_mul_le_mul_left _ (pow_pos hr 4)
    refine h.trans_eq ?_
    have hpow : (1 / 4 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) ^ 2 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm n, pow_mul]
      norm_num
    rw [radius, hpow, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hs : Summable (fun n => volume.real (bad n)) :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg) estimate
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _)
  have hfin : ∑' n, volume (bad n) ≠ ⊤ := by
    have h := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
    simp_rw [ofReal_measureReal (measure_ne_top _ _)] at h
    rw [← h]
    exact ENNReal.ofReal_ne_top
  simpa only [bad, mem_ofPred, not_le] using ae_eventually_notMem hfin


/-- One nonnegative `C` bounds the deviation of the visit proportion from `π/64`
by `C * (1/4)^n` at every base point and every box side `2^n` for `n ≥ 0`. -/
def Uniform (g : Axes) (A : Set Torus) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Torus),
    |avg (2 ^ n) g (hit A) x - mass| ≤ C * (1 / 4 : ℝ) ^ n

/-- For a target satisfying `Sandwich`, almost every choice of generators gives
discrepancy from `π/64` bounded by a constant times `(1/4)^n` at every base point and
every dyadic level `n ≥ 0`. -/
theorem Sandwich.ae_uniform {A : Set Torus} (ha : Sandwich A) :
    ∀ᵐ g : Axes, Uniform g A := by
  have hp (n) : 0 < radius n := by unfold radius; positivity
  have hs (n) : radius n ≤ 1 / 128 := by
    exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  choose I O hmI hmO lo hi move using fun n => ha (radius n) (hp n) (hs n)
  filter_upwards [ae_energy I hmI, ae_energy O hmO] with g hI hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hI.and hO)
  have hC : 1 ≤ (4 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  refine ⟨4 ^ N, by positivity, fun n x => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨a, ha, hlow⟩ := near_good (hmI n) _ _ (hp n) (hs n) (hN n hn).1 x
    obtain ⟨b, hb, hupp⟩ := near_good (hmO n) _ _ (hp n) (hs n) (hN n hn).2 x
    have left : avg (2 ^ n) g (hit (I n)) (x + a) ≤ avg (2 ^ n) g (hit A) x :=
      avg_mono _ _ _ _ fun z hz => (move n a ha (x + z)).1 (by rwa [add_right_comm])
    have right : avg (2 ^ n) g (hit A) x ≤ avg (2 ^ n) g (hit (O n)) (x + b) :=
      avg_mono _ _ _ _ fun z hz => by
        rw [add_right_comm]
        exact (move n b hb (x + z)).2 hz
    have hbound : 3 * radius n ≤ 4 ^ N * (1 / 4 : ℝ) ^ n := by
      unfold radius
      linarith [mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (1 / 4 : ℝ) ^ n),
        show 0 ≤ (1 / 4 : ℝ) ^ n by positivity]
    rw [abs_lt] at hlow hupp
    rw [abs_le]
    constructor <;> linarith [lo n, hi n]
  · have hbound : 1 ≤ 4 ^ N * (1 / 4 : ℝ) ^ n := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) (le_of_not_ge hn)
    obtain ⟨hl, hu⟩ := avg_hit_bounds (2 ^ n) g A x
    rw [abs_le, mass]
    constructor <;> linarith [pi_pos, pi_lt_four]

/-- Uniform discrepancy implies that a single positive box size suffices to reach
the target from every point. -/
lemma Uniform.reaches {g : Axes} {A : Set Torus} (h : Uniform g A) :
    ∃ L : ℕ, 0 < L ∧ ∀ x : Torus, ∃ u : Fin 10 → Fin L, x + shift g (word u) ∈ A := by
  obtain ⟨C, _, hc⟩ := h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by unfold mass; positivity : 0 < mass))).exists
  refine ⟨2 ^ n, by positivity, fun x => ?_⟩
  by_contra! h
  have hz : avg (2 ^ n) g (hit A) x = 0 := by
    simp [avg, hit, h]
  have := (abs_le.mp (hc n x)).1
  rw [hz] at this
  linarith

end MathlibExt.Geometry.CircleSquaring
