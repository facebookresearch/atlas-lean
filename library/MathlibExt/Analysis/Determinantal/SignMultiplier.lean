/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Determinantal.LineSlices
import MathlibExt.Analysis.Determinantal.ForestSelection
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A power-loss estimate for the sign multiplier

For real `p, q, r > 2` with `1 / p + 1 / q + 1 / r = 1` and `0 < η < 1`, there is a constant
`K ≥ 1` bounding the sign form on triples of complex Schwartz functions on `ℝ` by `K * δ ^ (-η)`
times the product of their respective `L^p`, `L^q` and `L^r` norms for every `0 < δ ≤ 1`. The
proof groups stopping times by dyadic thresholds for the high-amplitude tails.
-/

namespace MathlibExt.Analysis.Determinantal

open MeasureTheory Set Filter
open scoped SchwartzMap Topology

noncomputable section

private def lp (p : ℝ) (f : 𝓢(ℝ, ℂ)) := (eLpNorm f (ENNReal.ofReal p) volume).toReal

private def test (U : ℝ) (f : 𝓢(ℝ, ℂ)) (s : ℝ) := tailEnergy f (s / U) / s ^ 2

private def Threshold (U : ℝ) (f : 𝓢(ℝ, ℂ)) (s : ℤ → ℝ) : Prop :=
  ∀ j : ℤ, (∃ k : ℤ, s j = 2 ^ k) ∧ test U f (s j) ≤ 2 ^ j ∧ 2 ^ j < test U f (s j / 2)

private theorem dyadic_small {x : ℝ} (hx : 0 < x) : ∃ k : ℤ, (2 : ℝ) ^ k < x := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨-(n : ℤ), by simpa [zpow_neg, inv_pow] using hn⟩

private theorem dyadic_large (x : ℝ) : ∃ k : ℤ, x < (2 : ℝ) ^ k := by
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1 : ℝ) < 2)
  exact ⟨(n + 1 : ℕ), by rw [zpow_natCast]; exact (le_max_right 1 x).trans_lt hn⟩

private theorem tail_anti (f : 𝓢(ℝ, ℂ)) : Antitone (tailEnergy f) := by
  intro a b hab
  have hf : Integrable (fun x => ‖f x‖ ^ 2) :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using f.memLp 2 volume) (by decide)
  exact setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => hab.trans_lt hx)

private theorem tail_positive (f : 𝓢(ℝ, ℂ)) {b : ℝ} (hb : 0 < b) (hx : ∃ x, b < ‖f x‖) :
    0 < tailEnergy f b := by
  let U := {x | b < ‖f x‖}
  have hu : IsOpen U := isOpen_lt continuous_const f.continuous.norm
  have hi : Integrable (fun x => ‖f x‖ ^ 2) :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using f.memLp 2 volume) (by decide)
  rw [tailEnergy, integral_pos_iff_support_of_nonneg (by intro x; exact sq_nonneg _)
    hi.integrableOn]
  rw [Measure.restrict_apply (measurableSet_support (by fun_prop))]
  refine (hu.measure_pos volume hx).trans_le (measure_mono (fun x h => ⟨?_, h⟩))
  exact pow_ne_zero _ (hb.trans h).ne'

private theorem exists_threshold {U : ℝ} (hU : 0 < U) (f : 𝓢(ℝ, ℂ)) (hf : f ≠ 0) :
    ∃ s : ℤ → ℝ, Threshold U f s ∧ (∀ j, s (j + 1) = s j ∨ s (j + 1) = s j / 2) ∧
      Tendsto s atTop (𝓝 0) ∧ ∀ᶠ j in atBot, ∀ x, ‖f x‖ ≤ 2 * s j / U := by
  let B := ‖f.toBoundedContinuousFunction‖
  have hB (x : ℝ) : ‖f x‖ ≤ B := f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hpos : 0 < B := by
    by_contra! hn
    exact hf (by ext x; exact norm_le_zero_iff.mp ((hB x).trans hn))
  have hhalf : ∃ x, B / 2 < ‖f x‖ := by
    by_contra! hn
    have h₁ : B ≤ B / 2 := (BoundedContinuousFunction.norm_le (by positivity)).mpr hn
    linarith
  have ht := tail_positive f (by positivity) hhalf
  have hmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : test U f y ≤ test U f x :=
    (div_le_div_of_nonneg_right (tail_anti f (div_le_div_of_nonneg_right hxy hU.le))
      (sq_nonneg y)).trans (div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
        (by positivity) (pow_le_pow_left₀ hx.le hxy 2))
  have hex (j : ℤ) : ∃ k : ℤ, test U f (2 ^ k) ≤ 2 ^ j ∧
      ∀ l : ℤ, test U f (2 ^ l) ≤ 2 ^ j → k ≤ l := by
    apply Int.exists_least_of_bdd
    · obtain ⟨r, hr⟩ := dyadic_small (lt_min (by positivity : 0 < B / 2 * U)
        (Real.sqrt_pos.mpr (div_pos ht (by positivity : (0 : ℝ) < 2 ^ j))))
      refine ⟨r, fun k hk => ?_⟩
      by_contra! hkr
      obtain ⟨hx, hy⟩ := lt_min_iff.mp ((zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        hkr.le).trans_lt hr)
      have hh := tail_anti f ((div_lt_iff₀ hU).mpr hx).le
      have hl := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hy
      rw [Real.sq_sqrt (by positivity), lt_div_iff₀ (by positivity)] at hl
      unfold test at hk
      rw [div_le_iff₀ (by positivity)] at hk
      linarith
    · obtain ⟨k, hk⟩ := dyadic_large (B * U)
      have he : {x | (2 : ℝ) ^ k / U < ‖f x‖} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, notMem_empty, iff_false, not_lt]
        exact (hB x).trans ((le_div_iff₀ hU).mpr hk.le)
      refine ⟨k, ?_⟩
      simp only [test, tailEnergy, he, setIntegral_empty, zero_div]
      positivity
  choose k hk hmin using hex
  let s (j : ℤ) : ℝ := 2 ^ k j
  have hs (j) : 0 < s j := by unfold s; positivity
  have htest (j) : 2 ^ j < test U f (s j / 2) := by
    rw [show s j / 2 = (2 : ℝ) ^ (k j - 1) by simp [s, zpow_sub₀]]
    exact lt_of_not_ge fun h => by have := hmin j _ h; omega
  refine ⟨s, fun j => ⟨⟨k j, rfl⟩, hk j, htest j⟩, ?_, ?_, ?_⟩
  · intro j
    have h₁ := hmin (j + 1) (k j) ((hk j).trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    have h₂ : k j - 1 ≤ k (j + 1) := by
      by_contra! hlt
      have hl : s (j + 1) ≤ s j / 2 / 2 := by
        simpa [s, zpow_sub₀] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show k (j + 1) ≤ k j - 1 - 1 by omega)
      have ha := (hmono (hs _) hl).trans (hk (j + 1))
      have hb := htest j
      have hc := tail_anti f (div_le_div_of_nonneg_right (show s j / 2 / 2 ≤ s j / 2 by
        linarith [hs j]) hU.le)
      unfold test at ha hb
      rw [zpow_add₀ two_ne_zero, zpow_one, div_le_iff₀ (by have := hs j; positivity)] at ha
      rw [lt_div_iff₀ (by have := hs j; positivity)] at hb
      linarith [show 0 < (2 : ℝ) ^ j * (s j) ^ 2 by have := hs j; positivity]
    rcases show k (j + 1) = k j ∨ k (j + 1) = k j - 1 by omega with h | h
    · left; simp [s, h]
    · right; simp [s, h, zpow_sub₀]
  · refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun j => ha.trans (hs j), ?_⟩
    intro b hb
    obtain ⟨l, hl⟩ := dyadic_small hb
    obtain ⟨r, hr⟩ := dyadic_large (test U f (2 ^ l))
    filter_upwards [eventually_ge_atTop r] with j hj
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hmin j l
      (hr.le.trans (zpow_le_zpow_right₀ (by norm_num) hj)))).trans_lt hl
  · let a := B / 2 * U
    have ha : 0 < a := by unfold a; positivity
    have hh : 0 < test U f a := by
      unfold test a; rw [mul_div_cancel_right₀ _ hU.ne']; positivity
    obtain ⟨r, hr⟩ := dyadic_small hh
    filter_upwards [eventually_le_atBot r] with j hj x
    have he : a ≤ s j := by
      by_contra! hn
      exact hr.not_ge ((hmono (hs j) hn.le).trans
        ((hk j).trans (zpow_le_zpow_right₀ (by norm_num) hj)))
    exact (hB x).trans ((le_div_iff₀ hU).mpr (by unfold a at he; linarith))

private theorem sum_dyadic {b B : ℝ} (hb : 1 < b) (hB : 0 ≤ B) (S : Finset ℤ)
    (hs : ∀ j ∈ S, b ^ j ≤ B) : ∑ j ∈ S, b ^ j ≤ (1 - b⁻¹)⁻¹ * B := by
  have hb₀ : 0 < b := by linarith
  have hr := inv_lt_one_of_one_lt₀ hb
  obtain he | hne := S.eq_empty_or_nonempty
  · rw [he, Finset.sum_empty]; exact mul_nonneg (by positivity) hB
  let m := S.max' hne
  let d (j : ℤ) := (m - j).toNat
  have hd (j) (hj : j ∈ S) : (d j : ℤ) = m - j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' S j hj))
  have hi : Set.InjOn d S := by
    intro i hi j hj he
    have hcast : (d i : ℤ) = d j := by rw [he]
    rw [hd i hi, hd j hj] at hcast
    omega
  calc
    _ = (∑ j ∈ S.image d, b⁻¹ ^ j) * b ^ m := by
      rw [Finset.sum_image hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← zpow_natCast, hd j hj, inv_zpow, zpow_sub₀ hb₀.ne']
      field_simp
    _ ≤ _ := by
      apply mul_le_mul _ (hs _ (Finset.max'_mem S hne)) (by positivity) (by positivity)
      rw [← tsum_geometric_of_lt_one (inv_pos.mpr hb₀).le hr]
      exact (summable_geometric_of_lt_one (inv_pos.mpr hb₀).le hr).sum_le_tsum _
        (by intros; positivity)

private theorem grouped_thresholds {p U : ℝ} (f : 𝓢(ℝ, ℂ)) (s : ℤ → ℝ) (ht : Threshold U f s)
    (S : Finset ℤ) : ∃ R : Finset ℤ, ∑ j ∈ S, 2 ^ j * s j ^ p ≤
      ∑ k ∈ R, 8 * (2 ^ k : ℝ) ^ (p - 2) * tailEnergy f (2 ^ k / 2 / U) := by
  choose u hu using fun j => (ht j).1
  have hm : Set.MapsTo u S (S.image u) := fun _ hj => Finset.mem_image_of_mem _ hj
  refine ⟨S.image u, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_le_sum
  intro k _
  let V := S.filter fun j => u j = k
  have h₀ : 0 ≤ test U f (2 ^ k / 2) := by unfold test tailEnergy; positivity
  have hs (j) (hj : j ∈ V) : s j = (2 : ℝ) ^ k := by rw [hu j, (Finset.mem_filter.mp hj).2]
  have hb := sum_dyadic (by norm_num : (1 : ℝ) < 2) h₀ V (fun j hj => by
    rw [← hs j hj]; exact (ht j).2.2.le)
  calc
    _ = (∑ j ∈ V, (2 : ℝ) ^ j) * (2 ^ k : ℝ) ^ p := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [hs j hj]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2 ^ k : ℝ) ^ p)).trans
      rw [Real.rpow_sub (by positivity), Real.rpow_two]
      unfold test
      exact le_of_eq (by ring)

private theorem threshold_sum {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U : ℝ, 1 ≤ U → ∀ (f : 𝓢(ℝ, ℂ)) (s : ℤ → ℝ), Threshold U f s →
      ∀ S : Finset ℤ, (∑ j ∈ S, 2 ^ j * s j ^ p) ^ (1 / p) ≤ C * U ^ (1 - 2 / p) * lp p f := by
  have hp₀ : 0 < p := by linarith
  have he : 0 < p - 2 := sub_pos.mpr hp
  let b := (2 : ℝ) ^ (p - 2)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) he
  let D := 8 * (1 - b⁻¹)⁻¹ * b
  have hd : 0 < D := by
    have := inv_lt_one_of_one_lt₀ hb
    unfold D; positivity
  refine ⟨max 1 (D ^ (1 / p)), le_max_left _ _, ?_⟩
  intro U hU f s ht S
  obtain ⟨R, hr⟩ := grouped_thresholds (p := p) f s ht S
  let E (k : ℤ) := {x : ℝ | 2 ^ k / 2 / U < ‖f x‖}
  let F (k : ℤ) := (E k).indicator fun x => ‖f x‖ ^ 2
  have hE (k) : MeasurableSet (E k) :=
    measurableSet_lt measurable_const f.continuous.norm.measurable
  have hi : Integrable (fun x => ‖f x‖ ^ 2) :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using f.memLp 2 volume) (by decide)
  have hej (k : ℤ) : (2 ^ k : ℝ) ^ (p - 2) = b ^ k := by
    unfold b
    rw [← Real.rpow_mul_intCast (by norm_num), mul_comm (p - 2),
      Real.rpow_intCast_mul (by norm_num)]
  have hc (x : ℝ) : 8 * ∑ k ∈ R, b ^ k * F k x ≤ D * U ^ (p - 2) * ‖f x‖ ^ p := by
    let V := R.filter fun k : ℤ => 2 ^ k / 2 / U < ‖f x‖
    have hsum : ∑ k ∈ R, b ^ k * F k x = (∑ k ∈ V, b ^ k) * ‖f x‖ ^ 2 := by
      simp [V, F, E, indicator, Finset.sum_filter, Finset.sum_mul, mul_ite, ite_mul]
    have hu : 0 < U := by linarith
    have hv (k) (hk : k ∈ V) : b ^ k ≤ (2 * U * ‖f x‖) ^ (p - 2) := by
      have hx := (Finset.mem_filter.mp hk).2
      rw [div_lt_iff₀ hu, div_lt_iff₀ (by norm_num)] at hx
      rw [← hej]
      exact Real.rpow_le_rpow (by positivity) (by linarith) he.le
    rw [hsum]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sum_dyadic hb (by positivity) V hv) (sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 8)).trans
    have ht' : ‖f x‖ ^ (p - 2) * ‖f x‖ ^ 2 = ‖f x‖ ^ p := by
      rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (norm_nonneg _) he.le (by norm_num),
        sub_add_cancel]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by norm_num) hu.le]
    unfold D
    change 8 * (_ * (b * U ^ (p - 2) * _) * _) ≤ _
    exact le_of_eq (by linear_combination 8 * (1 - b⁻¹)⁻¹ * b * U ^ (p - 2) * ht')
  have hp₁ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hfp := (f.memLp (ENNReal.ofReal p) volume).integrable_norm_rpow hp₁ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp₀.le] at hfp
  have hsum : ∑ j ∈ S, 2 ^ j * s j ^ p ≤ D * U ^ (p - 2) * ∫ x, ‖f x‖ ^ p := by
    have hFi (k) : Integrable (fun x => b ^ k * F k x) := (hi.indicator (hE k)).const_mul _
    have hh := integral_mono ((integrable_finsetSum R (fun k _ => hFi k)).const_mul 8)
      (hfp.const_mul (D * U ^ (p - 2))) hc
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ (fun k _ => hFi k),
      Finset.mul_sum] at hh
    apply hr.trans
    apply le_trans _ hh
    apply Finset.sum_le_sum
    intro k _
    unfold F
    rw [integral_const_mul, integral_indicator (hE k), hej, mul_assoc]
    exact le_rfl
  have hpos (j) : 0 < s j := by obtain ⟨k, hk⟩ := (ht j).1; rw [hk]; positivity
  have hsn : 0 ≤ ∑ j ∈ S, 2 ^ j * s j ^ p := Finset.sum_nonneg fun j _ => by
    have := hpos j; positivity
  apply (Real.rpow_le_rpow hsn hsum (by positivity : 0 ≤ 1 / p)).trans
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hd.le (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ U), show (p - 2) * (1 / p) = 1 - 2 / p by field_simp]
  unfold lp
  rw [(f.memLp _ volume).eLpNorm_eq_integral_rpow_norm hp₁ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofReal (by positivity), one_div]
  gcongr
  exact le_max_right _ _

private theorem threshold_holder (p : Fin 3 → ℝ) (hp : ∀ i, 2 < p i) (hs : ∑ i, 1 / p i = 1)
    (s : Fin 3 → ℤ → ℝ) (hpos : ∀ i j, 0 < s i j) (S : Finset ℤ) :
    ∑ j ∈ S, (2 : ℝ) ^ j * ∏ i, s i j ≤
      ∏ i, (∑ j ∈ S, 2 ^ j * s i j ^ p i) ^ (1 / p i) := by
  obtain he | hne := S.eq_empty_or_nonempty
  · rw [he, Finset.sum_empty]
    exact Finset.prod_nonneg fun _ _ => by rw [Finset.sum_empty]; positivity
  let w (i : Fin 3) := 1 / p i
  let A (i : Fin 3) (j : ℤ) := 2 ^ j * s i j ^ p i
  let B (i) := ∑ j ∈ S, A i j
  have hw (i) : 0 < w i := by have := hp i; unfold w; positivity
  have ha (i j) : 0 < A i j := by have := hpos i j; unfold A; positivity
  have hb (i) : 0 < B i := Finset.sum_pos (fun _ _ => ha _ _) hne
  let N := ∏ i, B i ^ w i
  have hn : 0 < N := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hb i) _
  have hpt (j : ℤ) : ((2 : ℝ) ^ j * ∏ i, s i j) / N ≤ ∑ i, w i * (A i j / B i) := by
    have he : ∏ i, A i j ^ w i = (2 : ℝ) ^ j * ∏ i, s i j := by
      have he' (i) : A i j ^ w i = (2 ^ j : ℝ) ^ w i * s i j := by
        have hi : p i ≠ 0 := by linarith [hp i]
        have hx := hpos i j
        unfold A w
        rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.rpow_rpow_inv hx.le hi]
      simp_rw [he']
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by positivity),
        show ∑ i, w i = 1 from hs, Real.rpow_one]
    rw [← he]
    refine le_trans (le_of_eq ?_) (Real.geom_mean_le_arith_mean_weighted Finset.univ w
      (fun i => A i j / B i) (fun i _ => (hw i).le) hs
      (fun i _ => div_nonneg (ha i j).le (hb i).le))
    unfold N
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => (Real.div_rpow (ha i j).le (hb i).le _).symm
  change _ ≤ N
  apply (div_le_one hn).mp
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum fun j _ => hpt j).trans
  rw [Finset.sum_comm]
  refine le_of_eq (Eq.trans ?_ hs)
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← Finset.sum_div, show ∑ j ∈ S, A i j = B i from rfl,
    div_self (hb i).ne', mul_one]

private theorem removed_le {M u : ℝ} {T R : Finset Tile} {n : ℕ} {J : Fin n → Top}
    {a : Fin 3 → PacketIndex → ℝ} {s : Fin 3 → ℝ} (ha : ∀ i P, 0 ≤ a i P)
    (hs : ∀ i, 0 ≤ s i) (hc : ∀ z ∈ T, z ∉ R → ∃ r, z ∈ tree M u T (J r))
    {D B : ℝ} (hD : 1 ≤ D) (ht : ∀ L : Top, mass a (tree M u T L) ≤ D * width L.j * ∏ i, s i)
    (hw : ∑ r, width (J r).j ≤ B) : mass a (T \ R) ≤ D * B * ∏ i, s i := by
  have hcov (z) (hz : z ∈ T \ R) := hc z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2
  apply (mass_cover _ _ a ha hcov).trans
  apply (Finset.sum_le_sum (fun r _ => ht (J r))).trans
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by linarith))
    (Finset.prod_nonneg fun _ _ => hs _)

private theorem simultaneous {a : Fin 3 → PacketIndex → ℝ} (ha : ∀ i P, 0 ≤ a i P)
    {δ M u : ℝ} {T : Finset Tile} {s : Fin 3 → ℝ} {B : ℝ}
    (hh : ∀ i, ∃ R ⊆ T, SizeLE δ M u R i (a i) (s i) ∧ mass a (T \ R) ≤ B) :
    ∃ R ⊆ T, (∀ i, SizeLE δ M u R i (a i) (s i)) ∧ mass a T ≤ mass a R + 3 * B := by
  classical
  choose U hu hU using hh
  let R := T.filter fun z => ∀ i, z ∈ U i
  have hR : R ⊆ T := Finset.filter_subset _ _
  refine ⟨R, hR, fun i => (hU i).1.mono (fun _ hz => (Finset.mem_filter.mp hz).2 i) le_rfl, ?_⟩
  have hc (z) (hz : z ∈ T \ R) : ∃ i, z ∈ T \ U i := by
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp hz
    by_contra! he
    exact hn (Finset.mem_filter.mpr ⟨ht, fun i => by simpa [ht] using he i⟩)
  have hle := (mass_cover _ (fun i => T \ U i) a ha hc).trans
    (Finset.sum_le_sum (fun i _ => (hU i).2))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have he : mass a T = mass a (T \ R) + mass a R := (Finset.sum_sdiff hR).symm
  push_cast at hle
  linarith

private theorem iterate_sizes {δ M u : ℝ} {T : Finset Tile} (h : Regular δ M u T)
    {a : Fin 3 → PacketIndex → ℝ} (ha : ∀ i P, 0 ≤ a i P) {s : Fin 3 → ℤ → ℝ}
    (hpos : ∀ i j, 0 < s i j) (hlim : ∀ i, Tendsto (s i) atTop (𝓝 0))
    {j₀ : ℤ} (hstart : ∀ i, SizeLE δ M u T i (a i) (s i j₀))
    {B L : ℝ} (hB : 0 ≤ B) (ht : ∀ I : Finset ℤ, ∑ j ∈ I, 2 ^ j * ∏ i, s i j ≤ L)
    (hstep : ∀ R ⊆ T, ∀ j : ℤ, (∀ i, SizeLE δ M u R i (a i) (s i j)) →
      ∃ S ⊆ R, (∀ i, SizeLE δ M u S i (a i) (s i (j + 1))) ∧
        mass a R ≤ mass a S + B * (2 ^ j * ∏ i, s i j)) : mass a T ≤ B * L := by
  let cost (j : ℤ) := (2 : ℝ) ^ j * ∏ i, s i j
  have hi (j : ℤ) (hj : j₀ ≤ j) : ∃ R ⊆ T, (∀ i, SizeLE δ M u R i (a i) (s i j)) ∧
      mass a T ≤ mass a R + B * ∑ k ∈ Finset.Ico j₀ j, cost k := by
    induction j, hj using Int.leInduction with
    | base => exact ⟨T, Finset.Subset.refl _, hstart, by simp⟩
    | succ j hj ih =>
      obtain ⟨R, hR, hs, hm⟩ := ih
      obtain ⟨S, hS, hs', hm'⟩ := hstep R hR j hs
      refine ⟨S, hS.trans hR, hs', ?_⟩
      have he : Finset.Ico j₀ (j + 1) = insert j (Finset.Ico j₀ j) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [he, Finset.sum_insert (by simp)]
      change mass a R ≤ mass a S + B * cost j at hm'
      linarith
  have hm : Tendsto (fun j => ∏ i, s i j) atTop (𝓝 0) := by
    simp only [Fin.prod_univ_three]
    simpa using ((hlim 0).mul (hlim 1)).mul (hlim 2)
  let H := ∑ z ∈ T, width z.b.j
  have hend : Tendsto (fun j => (∏ i, s i j) * H + B * L) atTop (𝓝 (B * L)) := by
    simpa using (hm.mul_const H).add_const (B * L)
  apply ge_of_tendsto hend
  filter_upwards [eventually_ge_atTop j₀] with j hj
  obtain ⟨R, hR, hs, hcost⟩ := hi j hj
  apply hcost.trans
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ht _) hB)
  unfold H
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hR (by
    intro z _ _; exact mul_nonneg (Finset.prod_nonneg fun i _ => (hpos i j).le)
      (by unfold width; positivity)))
  apply Finset.sum_le_sum
  intro z hz
  have hw : 0 < width z.b.j := by unfold width; positivity
  rw [div_le_iff₀ (by positivity)]
  apply (Finset.prod_le_prod₀ (fun i _ => ha i (z.proj i)) (fun i _ =>
    (h.mono hR).coeff_le (hs i) hz)).trans
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_succ, Real.sq_sqrt hw.le, mul_assoc]

private theorem class_bound (p : Fin 3 → ℝ) (hp : ∀ i, 2 < p i) (hs : ∑ i, 1 / p i = 1)
    {β K : ℝ} {N : ℕ} (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : 8 ≤ N) (he : 5 < β * N) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {δ M u : ℝ} {T : Finset Tile}, Regular δ M u T →
      ∀ (F : Fin 3 → 𝓢(ℝ, ℂ)) (W : Fin 3 → PacketIndex → 𝓢(ℝ, ℂ)), (∀ i, Adapted N K (W i)) →
        mass (fun i => coeff (F i) (W i)) T ≤ C * M ^ (2 * β) * ∏ i, lp (p i) (F i) := by
  obtain ⟨B, hB, hforest⟩ := forest_bounds hβ.1 hN he hK
  obtain ⟨D, hD, htree⟩ := tree_bound
  choose A hA hsum using fun i => threshold_sum (hp i)
  have ha : 1 ≤ ∏ i, A i := by
    rw [Fin.prod_univ_three]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hA 0) (hA 1)) (hA 2)
  refine ⟨6 * D * B ^ 2 * ∏ i, A i, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hD) (one_le_pow₀ hB)) ha
  intro δ M u T h F W hW
  have hm : 1 ≤ M := by
    have hm₀ := pos_of_mul_pos_left (by linarith [h.scale.1] : 0 < M * δ) h.ratio.1.le
    linarith [h.scale.1, mul_le_mul_of_nonneg_left h.ratio.2 hm₀.le]
  have hm₀ := zero_lt_one.trans_le hm
  have hprod : 0 ≤ ∏ i, lp (p i) (F i) := Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  let a (i : Fin 3) := coeff (F i) (W i)
  have han (i P) : 0 ≤ a i P := norm_nonneg _
  by_cases hf : ∀ i, F i ≠ 0
  · let R := B * M ^ β
    have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hm hβ.1.le)
    let U := 2 * R
    have hu : 1 ≤ U := by unfold U; linarith
    have hu₀ := zero_lt_one.trans_le hu
    choose s ht hnext hlim hbeg using fun i => exists_threshold hu₀ (F i) (hf i)
    have hpos (i j) : 0 < s i j := by obtain ⟨k, hk⟩ := (ht i j).1; rw [hk]; positivity
    obtain ⟨j₀, hj₀⟩ := (eventually_all.mpr hbeg).exists
    have hstart (i) : SizeLE δ M u T i (a i) (s i j₀) := by
      have hh := (hforest h i (W i) (hW i) (F i)).1 _ (hj₀ i)
      change SizeLE δ M u T i (a i) (R * (2 * s i j₀ / (2 * R))) at hh
      have hr₀ := zero_lt_one.trans_le hr
      rwa [show R * (2 * s i j₀ / (2 * R)) = s i j₀ by field_simp] at hh
    have htot (I : Finset ℤ) : ∑ j ∈ I, 2 ^ j * ∏ i, s i j ≤
        (∏ i, A i) * U * ∏ i, lp (p i) (F i) := by
      apply (threshold_holder p hp hs s hpos I).trans
      refine (Finset.prod_le_prod₀ ?_ (fun i _ => hsum i U hu (F i) (s i) (ht i) I)).trans ?_
      · intro i _
        exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => by have := hpos i j; positivity) _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hu₀]
      have he : ∑ i, (1 - 2 / p i) = 1 := by
        rw [Fin.sum_univ_three] at hs ⊢
        simp only [div_eq_mul_inv] at hs ⊢
        linarith
      rw [he, Real.rpow_one]
    have hstep (S) (hS : S ⊆ T) (j : ℤ) (hsz : ∀ i, SizeLE δ M u S i (a i) (s i j)) :
        ∃ V ⊆ S, (∀ i, SizeLE δ M u V i (a i) (s i (j + 1))) ∧
          mass a S ≤ mass a V + (3 * D * R) * (2 ^ j * ∏ i, s i j) := by
      have h' := h.mono hS
      have hc (i) : ∃ V ⊆ S, SizeLE δ M u V i (a i) (s i (j + 1)) ∧
          mass a (S \ V) ≤ D * (R * 2 ^ j) * ∏ i, s i j := by
        rcases hnext i j with heq | heq
        · refine ⟨S, Finset.Subset.refl _, heq.symm ▸ hsz i, ?_⟩
          rw [Finset.sdiff_self, mass, Finset.sum_empty]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (hpos i j).le)
        obtain ⟨V, n, J, hv, hsize, hcov, hcost⟩ :=
          (hforest h' i (W i) (hW i) (F i)).2 _ (hpos i j) (hsz i)
        refine ⟨V, hv, ?_, ?_⟩
        · rw [heq]; exact hsize
        apply removed_le han (fun i => (hpos i j).le) hcov hD
          (htree h' a (fun i => s i j) han hsz)
        apply hcost.trans
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht i j).2.1 (by positivity : 0 ≤ R))
        have hle : s i j / U ≤ s i j / R :=
          div_le_div_of_nonneg_left (hpos i j).le (by positivity) (by unfold U; linarith)
        unfold test
        change R / s i j ^ 2 * tailEnergy (F i) (s i j / R) ≤ _
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_anti _ hle)
          (by positivity)) (sq_nonneg _)
      obtain ⟨V, hv, hv', hc'⟩ := simultaneous han hc
      exact ⟨V, hv, hv', hc'.trans (le_of_eq (by ring))⟩
    apply (iterate_sizes h han hpos hlim hstart (by positivity) htot hstep).trans
    rw [mul_comm 2 β, Real.rpow_mul hm₀.le, Real.rpow_two]
    unfold U R
    exact le_of_eq (by ring)
  push Not at hf
  obtain ⟨i, hi⟩ := hf
  have he (z : Tile) : (∏ k, a k (z.proj k)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [a, hi, coeff, pair]
  change mass a T ≤ _
  simp only [mass, he, zero_div, Finset.sum_const_zero]
  positivity

private theorem mass_bound (p : Fin 3 → ℝ) (hp : ∀ i, 2 < p i) (hs : ∑ i, 1 / p i = 1)
    {η K : ℝ} {N : ℕ} (hη : η ∈ Ioo (0 : ℝ) 1) (hN : 8 ≤ N) (he : 20 < η * N) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ T : Finset Tile, (∀ z ∈ T, Resonant δ z.b) →
      ∀ (F : Fin 3 → 𝓢(ℝ, ℂ)) (W : Fin 3 → PacketIndex → 𝓢(ℝ, ℂ)), (∀ i, Adapted N K (W i)) →
        mass (fun i => coeff (F i) (W i)) T ≤ C * δ ^ (-η) * ∏ i, lp (p i) (F i) := by
  have hβ : η / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
  obtain ⟨A, hA, hm⟩ := class_bound p hp hs hβ hN (by linarith) hK
  obtain ⟨B, hB, hc⟩ := exists_classes (by linarith [hη.1] : 0 < η / 2)
  have hC := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 65536)
    (show 0 ≤ η / 2 by linarith [hη.1])
  refine ⟨B * A * 65536 ^ (η / 2), one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hB hA) hC, ?_⟩
  intro δ hδ T hT F W hW
  obtain ⟨n, U, u, hn, hu, hz⟩ := hc δ hδ T hT
  have hd := hδ.1
  apply (mass_cover T U _ (fun _ _ => norm_nonneg _) hz).trans
  apply (Finset.sum_le_sum (fun i _ => hm (hu i) F W hW)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hprod : 0 ≤ ∏ i, lp (p i) (F i) := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  apply (mul_le_mul_of_nonneg_right hn (by positivity)).trans
  rw [show 2 * (η / 4) = η / 2 by ring, Real.div_rpow (by norm_num) hd.le,
    show -η = -(η / 2) + -(η / 2) by ring, Real.rpow_add hd, Real.rpow_neg hd.le]
  exact le_of_eq (by ring)

open Real (smoothTransition)

private def window (x : ℝ) : ℝ := smoothTransition (x + 1) - smoothTransition x

private def rise (x : ℝ) : ℝ := smoothTransition (x / 128 - 1)

private def annulus (x : ℝ) : ℝ := (rise x - rise (x / 2)) - (rise (-x) - rise (-x / 2))

private theorem rise_zero {x : ℝ} (hx : x ≤ 128) : rise x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem rise_one {x : ℝ} (hx : 256 ≤ x) : rise x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem rise_diff (x : ℝ) : rise x - rise (x / 2) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, sub_le_self _ (Real.smoothTransition.nonneg _)
    |>.trans (Real.smoothTransition.le_one _)⟩
  rcases le_total x 128 with hx | hx
  · rw [rise_zero hx, rise_zero (by linarith), sub_zero]
  exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))

private theorem window_support {x : ℝ} (hx : 1 < |x|) : window x = 0 := by
  unfold window
  rcases lt_abs.mp hx with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h.le, sub_self]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

private theorem annulus_support {x : ℝ} (hx : annulus x ≠ 0) : |x| ∈ Icc (128 : ℝ) 512 := by
  unfold annulus at hx
  constructor
  · by_contra! h
    rw [abs_lt] at h
    exact hx (by rw [rise_zero (by linarith), rise_zero (by linarith),
      rise_zero (by linarith), rise_zero (by linarith)]; ring)
  · by_contra! h
    rcases lt_abs.mp h with h | h
    · exact hx (by rw [rise_one (by linarith), rise_one (by linarith),
        rise_zero (by linarith), rise_zero (by linarith)]; ring)
    exact hx (by rw [rise_zero (by linarith), rise_zero (by linarith),
      rise_one (by linarith), rise_one (by linarith)]; ring)

private def block (n : ℕ) := Finset.Ico (-(n : ℤ)) (n : ℤ)

private theorem window_sum (n : ℕ) (x : ℝ) :
    ∑ k ∈ block n, window (x - k) =
      smoothTransition (x + n + 1) - smoothTransition (x - n + 1) := by
  have h := Finset.sum_Ico_int_sub n (fun k => smoothTransition (x - k + 1))
  have he (k : ℤ) : x - ((k + 1 : ℤ) : ℝ) + 1 = x - k := by push_cast; ring
  simp_rw [he] at h
  simpa [window, block] using h

private theorem window_sum_bounds (n : ℕ) (x : ℝ) :
    ∑ k ∈ block n, window (x - k) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.smoothTransition.monotone
      (by linarith))
  rw [window_sum]
  exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)

private theorem rise_sum (n : ℕ) (x : ℝ) :
    ∑ j ∈ block n, (rise (x * width j) - rise (x * width j / 2)) =
      rise (x * 2 ^ n) - rise (x / 2 ^ n) := by
  have h := Finset.sum_Ico_int_sub n (fun j => rise (x * width j))
  have he (j : ℤ) : x * width (j + 1) = x * width j / 2 := by
    unfold width; rw [zpow_add₀ two_ne_zero, zpow_one]; ring
  simp_rw [he] at h
  simpa [block, width, div_eq_mul_inv] using h

private def coords (w : ℝ × ℝ) : Fin 3 → ℝ := ![w.1, w.2, -(w.1 + w.2)]

private def symbol (δ : ℝ) (w : ℝ × ℝ) (b : Band) : ℝ :=
  annulus ((δ * w.2 - w.1) * width b.j) * ∏ i, window (coords w i * width b.j - b.k i)

private theorem symbol_resonant {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (w : ℝ × ℝ) (b : Band)
    (hs : symbol δ w b ≠ 0) : Resonant δ b := by
  have ha := annulus_support (left_ne_zero_of_mul hs)
  have hk (i : Fin 3) : |coords w i * width b.j - b.k i| ≤ 1 := by
    apply le_of_not_gt
    intro h
    exact right_ne_zero_of_mul hs (Finset.prod_eq_zero (Finset.mem_univ i) (window_support h))
  have h₀ := abs_le.mp (hk 0)
  have h₁ := abs_le.mp (hk 1)
  have h₂ := abs_le.mp (hk 2)
  simp only [coords, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  change -1 ≤ -(w.1 + w.2) * width b.j - b.k 2 ∧ -(w.1 + w.2) * width b.j - b.k 2 ≤ 1 at h₂
  have he : -1 ≤ δ * (w.2 * width b.j - b.k 1) ∧ δ * (w.2 * width b.j - b.k 1) ≤ 1 := by
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁.1 hδ.1.le,
      mul_le_mul_of_nonneg_left h₁.2 hδ.1.le, hδ.2]
  constructor
  · have hh : |(b.k 0 : ℝ) + b.k 1 + b.k 2| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    exact_mod_cast hh
  constructor
  · rcases le_abs.mp ha.1 with h | h
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl (by linarith))
  rw [abs_le]
  constructor <;> linarith [abs_le.mp ha.2]

private def truncation (n : ℕ) := n * 2 ^ n + 1

private def bands (δ : ℝ) (n : ℕ) : Finset Band := by
  classical
  let S := block n ×ˢ Fintype.piFinset (fun _ : Fin 3 => block (truncation n))
  exact (S.image fun t => Band.mk t.1 t.2).filter (Resonant δ)

private def weight (n : ℕ) (w : ℝ × ℝ) (j : ℤ) :=
  ∏ i : Fin 3, ∑ k ∈ block (truncation n), window (coords w i * width j - k)

private theorem sum_symbols {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (n : ℕ) (w : ℝ × ℝ) :
    ∑ b ∈ bands δ n, symbol δ w b =
      ∑ j ∈ block n, annulus ((δ * w.2 - w.1) * width j) * weight n w j := by
  classical
  unfold bands
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans
  · rw [Finset.sum_image, Finset.sum_product]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [symbol, weight]
      rw [← Finset.mul_sum, Finset.sum_prod_piFinset _
        (fun (i : Fin 3) (k : ℤ) => window (coords w i * width j - k))]
    · rintro ⟨j,k⟩ _ ⟨j',k'⟩ _ he
      simpa using he
  · exact fun b hb hn => Classical.byContradiction fun he =>
      hn (Finset.mem_filter.mpr ⟨hb, symbol_resonant hδ w b he⟩)

private theorem weighted_rise (n : ℕ) (w : ℝ × ℝ) (x : ℝ) :
    ∑ j ∈ block n, (rise (x * width j) - rise (x * width j / 2)) * weight n w j ∈
      Icc (0 : ℝ) 1 := by
  have hw (j) : weight n w j ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.prod_nonneg fun i _ => (window_sum_bounds _ _).1
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => (window_sum_bounds _ _).1)
      (fun _ _ => (window_sum_bounds _ _).2)) ?_
    simp
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (rise_diff _).1 (hw j).1
  apply (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (rise_diff _).1 (hw j).2).trans
  rw [rise_sum]
  exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)

private theorem symbols_bound {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (n : ℕ) (w : ℝ × ℝ) :
    |∑ b ∈ bands δ n, symbol δ w b| ≤ 1 := by
  rw [sum_symbols hδ]
  have he (x y : ℝ) : annulus x * y =
      (rise x - rise (x / 2)) * y - (rise (-x) - rise (-x / 2)) * y := sub_mul _ _ _
  simp_rw [he, ← neg_mul]
  rw [Finset.sum_sub_distrib]
  obtain ⟨hl, hu⟩ := weighted_rise n w (δ * w.2 - w.1)
  obtain ⟨hl', hu'⟩ := weighted_rise n w (-(δ * w.2 - w.1))
  rw [abs_le]; constructor <;> linarith

private theorem annulus_sum (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ block n, annulus (x * width j) = Real.sign x := by
  have hsum (n) : ∑ j ∈ block n, annulus (x * width j) =
      rise (x * 2 ^ n) - rise (x / 2 ^ n) - (rise (-x * 2 ^ n) - rise (-x / 2 ^ n)) := by
    unfold annulus
    simp_rw [← neg_mul]
    rw [Finset.sum_sub_distrib, rise_sum, rise_sum]
  have hlarge : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hc (t : ℝ) (ht : 0 < t) : ∀ᶠ n : ℕ in atTop,
      rise (t * 2 ^ n) - rise (t / 2 ^ n) = 1 ∧ rise (-t * 2 ^ n) - rise (-t / 2 ^ n) = 0 := by
    filter_upwards [hlarge.eventually (eventually_ge_atTop (256 / t)),
      hlarge.eventually (eventually_ge_atTop t)] with n ha hb
    have h₁ : 256 ≤ t * 2 ^ n := (div_le_iff₀' ht).mp ha
    have h₂ : t / 2 ^ n ≤ 1 := (div_le_one (by positivity)).mpr hb
    rw [rise_one h₁, rise_zero (by linarith : t / 2 ^ n ≤ 128),
      rise_zero (by rw [neg_mul]; linarith : -t * 2 ^ n ≤ 128),
      rise_zero (by rw [neg_div]; linarith [show 0 < t / 2 ^ n by positivity] : -t / 2 ^ n ≤ 128)]
    norm_num
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · filter_upwards [hc (-x) (neg_pos.mpr hx)] with n h
    rw [neg_neg] at h
    rw [hsum, h.1, h.2, Real.sign_of_neg hx]; ring
  · exact Eventually.of_forall fun n => by simp [annulus, Real.sign_zero]
  filter_upwards [hc x hx] with n h
  rw [hsum, h.1, h.2, Real.sign_of_pos hx, sub_zero]

private theorem eventual_symbol {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (w : ℝ × ℝ) :
    ∀ᶠ n : ℕ in atTop, ∑ b ∈ bands δ n, symbol δ w b = Real.sign (δ * w.2 - w.1) := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i, |coords w i| ≤ n :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he, annulus_sum (δ * w.2 - w.1)] with n hn h
  rw [sum_symbols hδ, ← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : width j ≤ 2 ^ n := by
    rw [width, ← zpow_neg, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by have := (Finset.mem_Ico.mp hj).1; omega)
  suffices weight n w j = 1 by rw [this, mul_one]
  apply Finset.prod_eq_one
  intro i _
  have h₁ : |coords w i * width j| ≤ n * (2 : ℝ) ^ n := by
    rw [abs_mul, abs_of_pos (show 0 < width j by unfold width; positivity)]
    exact mul_le_mul (hn i) hp (by unfold width; positivity) (by positivity)
  rw [window_sum, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos,
    sub_zero] <;> unfold truncation <;> push_cast <;> linarith [abs_le.mp h₁]

private theorem cutoffs : ∃ χ ψ : 𝓢(ℝ, ℂ), (∀ x, χ x = (window x : ℂ)) ∧
    ∀ x, ψ x = (annulus x : ℂ) := by
  have hc : HasCompactSupport (fun x => (window x : ℂ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro x hx
    rw [window_support (lt_of_not_ge fun he => hx (abs_le.mp he)), Complex.ofReal_zero]
  have hd : HasCompactSupport (fun x => (annulus x : ℂ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-512 : ℝ)) (b := 512)) ?_
    intro x hx
    have he : annulus x = 0 := Classical.byContradiction fun hn =>
      hx (abs_le.mp (annulus_support hn).2)
    rw [he, Complex.ofReal_zero]
  have h₁ : ContDiff ℝ (↑(⊤ : ℕ∞)) window := by
    unfold window
    exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  have h₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) rise := by
    unfold rise
    exact Real.smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => x / 128 - 1))
  have h₃ : ContDiff ℝ (↑(⊤ : ℕ∞)) annulus := by unfold annulus; fun_prop
  exact ⟨hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h₁),
    hd.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h₃), fun _ => rfl, fun _ => rfl⟩

private theorem sign_expansion : ∃ χ ψ : 𝓢(ℝ, ℂ), (∀ x : ℝ, 1 < |x| → χ x = 0) ∧
    ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ F : Fin 3 → 𝓢(ℝ, ℂ), ∃ S : ℕ → Finset Band,
      (∀ n, ∀ b ∈ S n, Resonant δ b) ∧
      Tendsto (fun n => ∑ b ∈ S n, bandForm χ ψ δ F b) atTop
        (𝓝 (signForm δ (F 0) (F 1) (F 2))) := by
  classical
  obtain ⟨χ, ψ, hχ, hψ⟩ := cutoffs
  refine ⟨χ, ψ, fun x hx => by rw [hχ, window_support hx, Complex.ofReal_zero], ?_⟩
  intro δ hδ F
  let G := spectrum (F 0) (F 1) (F 2)
  let f (b) (w : ℝ × ℝ) := G w * (symbol δ w b : ℂ)
  have hg : Integrable G := integrable_spectrum _ _ _
  have hi (b : Band) : Integrable (f b) := by
    have hc : Continuous (fun w : ℝ × ℝ => (symbol δ w b : ℂ)) := by
      have hx (i : Fin 3) : Continuous (fun w => coords w i) := by
        fin_cases i <;> norm_num [coords] <;> fun_prop
      have hsm := Real.smoothTransition.continuous
      unfold symbol annulus rise window
      fun_prop
    apply hg.mul_bdd hc.aestronglyMeasurable (c := 1)
    refine Eventually.of_forall fun w => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, symbol, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
    · unfold annulus
      obtain ⟨h₁, h₂⟩ := rise_diff ((δ * w.2 - w.1) * width b.j)
      obtain ⟨h₃, h₄⟩ := rise_diff (-((δ * w.2 - w.1) * width b.j))
      rw [abs_le]; constructor <;> linarith
    · rw [Finset.abs_prod]
      have hw (x : ℝ) : |window x| ≤ 1 := by
        unfold window
        rw [abs_le]
        constructor <;> linarith [Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x,
          Real.smoothTransition.nonneg (x + 1), Real.smoothTransition.le_one (x + 1)]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hw _)).trans (by simp)
  have he (n : ℕ) : ∑ b ∈ bands δ n, bandForm χ ψ δ F b =
      ∫ w, G w * ((∑ b ∈ bands δ n, symbol δ w b : ℝ) : ℂ) := by
    have hb (b) : bandForm χ ψ δ F b = ∫ w, f b w := by
      unfold bandForm
      apply integral_congr_ae
      refine Eventually.of_forall fun w => ?_
      simp only [hχ, hψ, f, G, symbol, coords, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]
    simp_rw [hb]
    rw [← integral_finsetSum _ fun b _ => hi b]
    simp only [f, Complex.ofReal_sum, Finset.mul_sum]
  refine ⟨bands δ, fun _ _ hb => (Finset.mem_filter.mp hb).2, ?_⟩
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun w => ‖G w‖) _ hg.norm
  · exact fun n => Eventually.of_forall fun w => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (symbols_bound hδ n w)
  · exact Eventually.of_forall fun w => tendsto_const_nhds.congr' (by
      filter_upwards [eventual_symbol hδ w] with n hn
      rw [hn])
  · intro n
    simp only [Complex.ofReal_sum, Finset.mul_sum]
    exact (integrable_finsetSum _ fun b _ => hi b).aestronglyMeasurable

/-- For real `p, q, r > 2` with `1 / p + 1 / q + 1 / r = 1` and `0 < η < 1`, there is a
constant `K ≥ 1` such that for every slope `0 < δ ≤ 1` and complex Schwartz functions `A, B, C`
on `ℝ`, `‖signForm δ A B C‖` is at most `K * δ ^ (-η)` times the product of their respective
`L^p`, `L^q` and `L^r` norms. -/
public theorem signForm_bound (p q r η : ℝ) (hp : 2 < p) (hq : 2 < q) (hr : 2 < r)
    (hs : 1 / p + 1 / q + 1 / r = 1) (hη : η ∈ Ioo (0 : ℝ) 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ A B C : 𝓢(ℝ, ℂ),
      ‖signForm δ A B C‖ ≤ K * δ ^ (-η) * (eLpNorm A (ENNReal.ofReal p) volume).toReal *
        (eLpNorm B (ENNReal.ofReal q) volume).toReal *
          (eLpNorm C (ENNReal.ofReal r) volume).toReal := by
  obtain ⟨χ, ψ, hχ, hexp⟩ := sign_expansion
  obtain ⟨N, hN⟩ := exists_nat_gt (max 8 (20 / η))
  obtain ⟨h₈, he⟩ := max_lt_iff.mp hN
  obtain ⟨K, hK, hpack⟩ := packet_reduction N χ ψ hχ
  have he' : 20 < η * N := by rw [mul_comm]; exact (div_lt_iff₀ hη.1).mp he
  have hN' : 8 ≤ N := by exact_mod_cast h₈.le
  obtain ⟨D, hD, hmass⟩ := mass_bound ![p, q, r] (by
    intro i
    fin_cases i <;> assumption) (by simpa [Fin.sum_univ_three] using hs) hη hN' he' hK
  refine ⟨K * D, one_le_mul_of_one_le_of_one_le hK hD, ?_⟩
  intro δ hδ A B C
  let F := ![A, B, C]
  obtain ⟨S, hS, hlim⟩ := hexp δ hδ F
  obtain ⟨W, hW, hred⟩ := hpack δ hδ F
  apply le_of_tendsto hlim.norm
  refine Eventually.of_forall fun n => ?_
  refine le_trans (hred (S n) _ (fun T hT =>
    hmass δ hδ T (fun z hz => hS n _ (hT z hz)) F W hW)) ?_
  simp only [Fin.prod_univ_three, F, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, lp, mul_assoc]
  exact le_rfl

end

end MathlibExt.Analysis.Determinantal
