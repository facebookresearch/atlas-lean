/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LurothDiophantineApproximation
import MathlibExt.NumberTheory.LurothDiophantineApproximationRpowLimsup
import MathlibExt.NumberTheory.LurothBorelBernstein
import MathlibExt.NumberTheory.MetricDiophantineApproximation
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hausdorff dimension of Lüroth power approximation sets

For the upper bound we sum the costs of the approximation intervals, separating the last
digit from the preceding cylinder. For the lower bound we use only convergents ending in
digit five: their cylinders recur almost everywhere and fit inside the enlarged balls
in the mass transference principle.
-/

noncomputable section

namespace MetaMathlibExt

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
open exists_not_antitone_dimH_lurothWellApproximableSet_eq_zero

namespace LurothPower

private abbrev Prefix (n : ℕ) := {d : Fin n → ℕ | (∀ i, 2 ≤ d i) ∧ d ∈ univ}

private def scale {n : ℕ} (d : Prefix n) : ℕ := ∏ i, d.val i * (d.val i - 1)

private lemma scale_ge {n : ℕ} (d : Prefix n) : 2 ^ n ≤ scale d := by
  calc
    _ = ∏ _i : Fin n, (2 : ℕ) := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ =>
      (d.property.1 i).trans (Nat.le_mul_of_pos_right _ (by have := d.property.1 i; omega))

private lemma total_weight (n : ℕ) :
    (∑' d : Prefix n, ENNReal.ofReal (scale d : ℝ)⁻¹) = 1 := by
  obtain ⟨ν, _, hν, _⟩ :=
    volume_lurothConsecutiveDigits_zero_one_integral.measurePreserving_digitSeq
  rw [← measure_univ (μ := Measure.pi fun _ : Fin n => ν), lurothDigitPi_apply hν]
  apply tsum_congr
  intro d
  rw [scale, Nat.cast_prod, ← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => by positivity)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_mul, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) (d.property.1 i)),
    Nat.cast_one, one_div]

-- The excess exponent gives geometric decay in the length of the prefix.
private lemma prefix_sum {p : ℝ} (hp : p < -1) :
    (∑' n, ∑' d : Prefix n, ENNReal.ofReal ((scale d : ℝ) ^ p)) ≠ ∞ := by
  let r := (2 : ℝ) ^ (p + 1)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ r := by unfold r; positivity
  refine ne_top_of_le_ne_top (summable_geometric_of_lt_one hr0 hr).tsum_ofReal_ne_top
    (tsum_le_tsum fun n => ?_)
  calc
    _ ≤ ∑' d : Prefix n, ENNReal.ofReal (scale d : ℝ)⁻¹ * ENNReal.ofReal (r ^ n) := by
      apply tsum_le_tsum
      intro d
      have h : (2 : ℝ) ^ n ≤ scale d := by exact_mod_cast scale_ge d
      have hpos : 0 < (scale d : ℝ) := lt_of_lt_of_le (by positivity) h
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (scale d : ℝ)⁻¹ * (scale d : ℝ) ^ (p + 1) := by
          rw [Real.rpow_add hpos, Real.rpow_one]; field_simp
        _ ≤ (scale d : ℝ)⁻¹ * ((2 : ℝ) ^ n) ^ (p + 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) h
            (by linarith)) (by positivity)
        _ = _ := by
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
            Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := by rw [ENNReal.tsum_mul_right, total_weight, one_mul]

private abbrev Word := Σ n, Prefix n × ℕ

private def denom (w : Word) := w.2.2 * scale w.2.1

private lemma cost_sum {p : ℝ} (hp : p < -1) :
    (∑' w : Word, ENNReal.ofReal ((denom w : ℝ) ^ p)) ≠ ∞ := by
  rw [tsum_sigma']
  have h (n : ℕ) : (∑' w : Prefix n × ℕ, ENNReal.ofReal ((denom ⟨n, w⟩ : ℝ) ^ p)) =
      (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ p)) *
        ∑' d : Prefix n, ENNReal.ofReal ((scale d : ℝ) ^ p) := by
    rw [tsum_prod', ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro d
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro k
    simp only [denom, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (Real.summable_nat_rpow.mpr hp).tsum_ofReal_ne_top (prefix_sum hp)

private def digits (w : Word) (j : ℕ) : ℕ := if h : j < w.1 then w.2.1.val ⟨j, h⟩ else w.2.2

private lemma word_of_point {x : ℝ} (hx : x ∈ Ioc 0 1) (n : ℕ) :
    ∃ w : Word, denom w = lurothDenominator (lurothDigitSeq x) n ∧
      lurothConvergent (digits w) w.1 = lurothConvergent (lurothDigitSeq x) n := by
  let d := lurothDigitSeq x
  let a : Prefix n := ⟨fun i => d i, fun i => digit_ge_two hx i, mem_univ _⟩
  let w : Word := ⟨n, a, d n⟩
  have hd (j : ℕ) (hj : j ≤ n) : digits w j = d j := by
    rcases hj.eq_or_lt with rfl | h
    · simp [digits, w]
    · simp [digits, w, h, a]
  refine ⟨w, ?_, ?_⟩
  · exact congrArg (d n * ·) (Fin.prod_univ_eq_prod_range (fun i => d i * (d i - 1)) n)
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have he : lurothDenominator (digits w) k = lurothDenominator d k := by
      rw [lurothDenominator, lurothDenominator, hd k hk']
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [hd j ((Finset.mem_range.mp hj).le.trans hk')]
    rw [he]

private lemma upper (τ : ℝ) (hτ : 0 ≤ τ) :
    dimH (lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) ≤ ENNReal.ofReal (1 / (1 + τ)) := by
  apply dimH_le
  intro s hs
  by_contra! h
  have ha : 0 < 1 + τ := by positivity
  have hlt : 1 / (1 + τ) < (s : ℝ) := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h
  have hp : -(1 + τ) * (s : ℝ) < -1 := by linarith [(div_lt_iff₀ ha).mp hlt]
  let R (q : ℕ) := (q : ℝ) ^ (-(1 + τ))
  let c (w : Word) : ℝ := lurothConvergent (digits w) w.1
  let T (N : ℕ) (w : Word) := if N ≤ denom w then Icc (c w) (c w + R (denom w)) else ∅
  have hdiam N w : ediam (T N w) ≤ ENNReal.ofReal (R (denom w)) := by
    unfold T
    split <;> simp [Real.ediam_Icc]
  have hlim : Tendsto (fun N => ENNReal.ofReal (R N)) atTop (𝓝 0) := by
    have hr := tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
    simpa only [R, Real.rpow_neg (Nat.cast_nonneg _), Function.comp_def, ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal hr
  have hbound : ∀ᶠ N in atTop, ∀ w, ediam (T N w) ≤ ENNReal.ofReal (R N) := by
    filter_upwards [eventually_gt_atTop 0] with N hN w
    by_cases hq : N ≤ denom w
    · exact (hdiam N w).trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr hq) (by linarith)))
    · simp [T, hq]
  have hcov N : lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹) ⊆ ⋃ w, T N w := by
    intro x hx
    obtain ⟨n, hn, he⟩ := frequently_atTop.mp hx.2 N
    obtain ⟨w, hq, hc⟩ := word_of_point hx.1 n
    refine mem_iUnion.mpr ⟨w, ?_⟩
    have hpos := (lurothConvergent_lt_le x hx.1 n).1
    have hq0 : (0 : ℝ) < lurothDenominator (lurothDigitSeq x) n :=
      Nat.cast_pos.mpr (denominator_pos hx.1 n)
    have hN : N ≤ denom w := hq.symm ▸ hn.trans (index_le_denominator hx.1 n)
    simp only [T, ite_eq_left hN, c, hq, hc, R, Real.rpow_neg hq0.le, Real.rpow_add hq0,
      Real.rpow_one, mul_inv_rev]
    rw [abs_of_pos hpos, div_eq_mul_inv] at he
    exact ⟨(sub_pos.mp hpos).le, (sub_le_iff_le_add').mp he.le⟩
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum (s : ℝ) _ _ hlim T hbound (.of_forall hcov)
  apply cost_sum hp (top_unique ?_)
  rw [← hs]
  refine hμ.trans (liminf_le_of_frequently_le' (.of_forall fun N => tsum_le_tsum fun w => ?_))
  refine (ENNReal.rpow_le_rpow (hdiam N w) s.2).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) s.2,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  rfl

private def recurrent : Set ℝ := {x ∈ Ioc 0 1 | ∃ᶠ n in atTop, lurothDigitSeq x n = 5}

private lemma volume_recurrent : volume recurrent = 1 := by
  let F : (Fin 1 → ℕ) → ℝ := fun d => if d 0 = 5 then 1 else 0
  have h := (volume_lurothConsecutiveDigits_zero_one F (fun _ => 1)).2
  have hpos : (∑' d : Fin 1 → ℕ, if (∀ i, 2 ≤ d i) ∧ 1 ≤ F d then
      ∏ i, ENNReal.ofReal (1 / ((d i : ℝ) * ((d i : ℝ) - 1))) else 0) ≠ 0 := by
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (le_tsum _ (fun _ => 5))
    norm_num [F, Fin.prod_univ_one, ENNReal.ofReal_pos]
  have hF (d : Fin 1 → ℕ) : 1 ≤ F d ↔ d 0 = 5 := by
    by_cases hd : d 0 = 5 <;> simp [F, hd]
  simpa [hF, recurrent] using h (ENNReal.tsum_const_eq_top_of_ne_zero hpos)

private lemma zero_lower :
    1 ≤ dimH (lurothWellApproximableSet (fun q => ((q : ℝ) ^ (0 : ℝ))⁻¹)) := by
  have hsub : recurrent ⊆ lurothWellApproximableSet (fun q => ((q : ℝ) ^ (0 : ℝ))⁻¹) := by
    rintro x ⟨hx, hf⟩
    refine ⟨hx, hf.mono fun n hn => ?_⟩
    obtain ⟨hpos, hle⟩ := lurothConvergent_lt_le x hx n
    have hq : (0 : ℝ) < lurothDenominator (lurothDigitSeq x) n :=
      Nat.cast_pos.mpr (denominator_pos hx n)
    simp only [abs_of_pos hpos, Real.rpow_zero, inv_one]
    apply hle.trans_lt
    rw [hn]
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  refine le_trans ?_ (dimH_mono hsub)
  by_contra! h
  have hz := hausdorffMeasure_of_dimH_lt (d := (1 : ℝ≥0))
    (by simpa using h : dimH recurrent < ↑(1 : ℝ≥0))
  simp [hausdorffMeasure_real, volume_recurrent] at hz

private def selected (τ : ℝ) := {t ∈ lurothTripleSet | t.2.2 = 5 ∧ 4 ≤ (t.2.1 : ℝ) ^ τ}

private lemma large_triple {τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ recurrent) (N : ℕ) :
    ∃ t ∈ selected τ, N ≤ t.2.1 ∧ x ∈ Ioc (t.1 : ℝ) (t.1 + (4 * (t.2.1 : ℝ))⁻¹) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4)
  obtain ⟨n, hn, hd⟩ := frequently_atTop.mp hx.2 (max N K)
  have hq := hn.trans (index_le_denominator hx.1 n)
  refine ⟨(_, _, _), ⟨⟨x, hx.1, n, rfl⟩, hd, hK _ ((le_max_right N K).trans hq)⟩,
    (le_max_left N K).trans hq, ?_⟩
  obtain ⟨hpos, hle⟩ := lurothConvergent_lt_le x hx.1 n
  refine ⟨sub_pos.mp hpos, (sub_le_iff_le_add').mp ?_⟩
  rw [hd, show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num, one_div] at hle
  exact hle

private lemma enumerate {τ : ℝ} (hτ : 0 < τ) :
    ∃ t : ℕ → ℚ × ℕ × ℕ, range t = selected τ ∧ Tendsto (fun n => (t n).2.1) atTop atTop := by
  have hinf : (selected τ).Infinite := by
    intro hf
    obtain ⟨N, hN⟩ := (hf.image (fun t => t.2.1)).bddAbove
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (volume_recurrent.trans_ne one_ne_zero)
    obtain ⟨t, ht, hq, _⟩ := large_triple hτ hx (N + 1)
    exact Nat.not_succ_le_self N (hq.trans (hN ⟨t, ht, rfl⟩))
  obtain ⟨inst⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp ⟨to_countable _, hinf⟩
  let e := (Denumerable.eqv (selected τ)).symm
  let t := fun n => (e n).val
  have hi : Function.Injective t := Subtype.val_injective.comp e.injective
  refine ⟨t, ?_, tendsto_atTop.mpr fun N => ?_⟩
  · ext a
    constructor
    · rintro ⟨n, rfl⟩
      exact (e n).property
    · intro ha
      exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  · obtain ⟨K, hK⟩ := ((finite_lurothTriples_below N).preimage hi.injOn).bddAbove
    filter_upwards [eventually_gt_atTop K] with n hn
    exact le_of_not_gt fun h => hn.not_ge (hK ⟨(e n).property.1, h⟩)

private lemma radii {q τ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (h : 4 ≤ q ^ τ) :
    (q ^ (1 + τ))⁻¹ ≤ (4 * q)⁻¹ ∧
      (4 * q)⁻¹ ≤ ((q ^ (1 + τ))⁻¹ / 4) ^ (1 / (1 + τ)) := by
  constructor
  · rw [Real.rpow_add hq, Real.rpow_one, mul_comm q]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right h hq.le)
  · have ha : 0 < 1 + τ := by positivity
    have hs : 1 / (1 + τ) ≤ 1 := (div_le_one ha).mpr (by linarith)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.inv_rpow (by positivity),
      ← Real.rpow_mul hq.le, mul_one_div_cancel ha.ne', Real.rpow_one, mul_inv_rev,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs)

private lemma lower {τ : ℝ} (hτ : 0 < τ) :
    let L := lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)
    μH[1 / (1 + τ)] L = ∞ ∧ ENNReal.ofReal (1 / (1 + τ)) ≤ dimH L := by
  intro L
  obtain ⟨t, ht, htend⟩ := enumerate hτ
  let s := 1 / (1 + τ)
  let q (n : ℕ) : ℝ := (t n).2.1
  let a (n : ℕ) : ℝ := (t n).1
  let R (n : ℕ) := (q n ^ (1 + τ))⁻¹
  let W (n : ℕ) := (4 * q n)⁻¹
  let r (n : ℕ) := R n / 4
  let c (n : ℕ) := a n + 2 * r n
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s < 1 := (div_lt_one (by positivity : 0 < 1 + τ)).mpr (by linarith)
  have ht' (n : ℕ) : t n ∈ selected τ := ht ▸ mem_range_self n
  have hq (n : ℕ) : 0 < q n := by
    apply Nat.cast_pos.mpr
    obtain ⟨y, hy, k, he⟩ := (ht' n).1
    rw [he]
    exact denominator_pos hy k
  have hr (n : ℕ) : 0 < r n := by
    have := hq n
    unfold r R
    positivity
  have hw n : R n ≤ W n ∧ W n ≤ r n ^ s := radii (hq n) hτ (ht' n).2.2
  -- Leave a margin at both ends of the open approximation window.
  have hsmall n : closedBall (c n) (r n) ⊆ Ioo (a n) (a n + R n) := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq, abs_le] at hx
    have he : R n = 4 * r n := by unfold r; ring
    dsimp only [c] at hx
    exact ⟨by linarith [hx.1, hr n], by linarith [hx.2, hr n]⟩
  have hunit n : closedBall (c n) (r n) ⊆ Icc 0 1 := by
    intro x hx
    obtain ⟨hl, hu⟩ := hsmall n hx
    have hW : W n ≤ 1 / q n := by
      rw [one_div]
      exact inv_anti₀ (hq n) (by linarith [hq n])
    exact Ioo_subset_Icc_self (Ioo_subset_Ioo_of_mem_lurothTripleSet (ht' n).1
      ⟨hl, hu.trans_le (add_le_add_right ((hw n).1.trans hW) _)⟩)
  have hlim : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop (by positivity : 0 < 1 + τ)).comp
      (tendsto_natCast_atTop_atTop.comp htend)
    simpa only [r, R, q, Function.comp_def, zero_div] using
      (tendsto_inv_atTop_zero.comp h).div_const 4
  have hbig : volume (Icc (0 : ℝ) 1 ∩ limsup (fun n => closedBall (c n) (r n ^ s)) atTop) = 1 := by
    refine le_antisymm ((measure_mono inter_subset_left).trans_eq (by simp [Real.volume_Icc])) ?_
    rw [← volume_recurrent]
    apply measure_mono
    intro x hx
    refine ⟨Ioc_subset_Icc_self hx.1, mem_limsup_iff_frequently_mem.mpr (frequently_atTop.mpr ?_)⟩
    intro N
    obtain ⟨K, hK⟩ := ((finite_Iio N).image (fun n => (t n).2.1)).bddAbove
    obtain ⟨u, hu, hlarge, hmem⟩ := large_triple hτ hx (K + 1)
    obtain ⟨n, rfl⟩ : u ∈ range t := ht.symm ▸ hu
    have hn : N ≤ n := le_of_not_gt fun h => Nat.not_succ_le_self K
      (hlarge.trans (hK ⟨n, h, rfl⟩))
    refine ⟨n, hn, ?_⟩
    change x ∈ Ioc (a n) (a n + W n) at hmem
    rw [mem_closedBall, Real.dist_eq, abs_le]
    have he : R n = 4 * r n := by unfold r; ring
    dsimp only [c]
    constructor <;> linarith [hmem.1, hmem.2, (hw n).1, (hw n).2, hr n]
  have hsub : limsup (fun n => closedBall (c n) (r n)) atTop ⊆ L := by
    intro x hx
    have hf := mem_limsup_iff_frequently_mem.mp hx
    unfold L
    rw [lurothWellApproximableSet_rpow_eq_limsup τ hτ.le]
    intro hfin
    obtain ⟨K, hK⟩ := (hfin.image (fun u => u.2.1)).bddAbove
    obtain ⟨n, hn, hlarge⟩ := (hf.and_eventually (htend.eventually_gt_atTop K)).exists
    have hm := hsmall n hn
    apply hlarge.not_ge
    refine hK ⟨t n, ⟨(ht' n).1, hm, hm.1, ?_⟩, rfl⟩
    rw [(ht' n).2.1, show ((5 : ℕ) : ℝ) - 1 = 4 by norm_num]
    exact hm.2.le.trans (add_le_add_right (hw n).1 _)
  obtain ⟨hμ, hd⟩ := hausdorffMeasure_limsup_closedBall_of_volume c r s hs hs1
    (fun n => (hr n).le) hunit hlim hbig
  exact ⟨top_unique (hμ ▸ measure_mono hsub), hd.trans (dimH_mono hsub)⟩

end LurothPower

/-- **Hausdorff dimension and measure of Lüroth well approximable sets for powers.** For
$x \in (0, 1]$ let $P_n(x)/Q_n(x)$ be the $n$-th Lüroth convergent of $x$, with Lüroth
denominator $Q_n(x)$. For a real number $\tau \ge 0$ let $L(\tau)$ be the set of $x \in (0, 1]$
such that $|x - P_n(x)/Q_n(x)| < Q_n(x)^{-\tau}/Q_n(x)$ for infinitely many $n$, that is, the set
of Lüroth $\psi$-well approximable numbers for $\psi(q) = q^{-\tau}$. Then the Hausdorff dimension
of $L(\tau)$ is $1/(1 + \tau)$, and if $\tau > 0$, the $1/(1 + \tau)$-dimensional Hausdorff
measure of $L(\tau)$ is infinite.

The source also states the measure claim at $\tau = 0$, where it fails: $L(0)$ is contained in
$(0, 1]$, so its $1$-dimensional Hausdorff measure is at most $1$.

Source: Ying Wai Lee, *Lüroth Expansions in Diophantine Approximation: Metric
Properties and Conjectures*, INTEGERS 26 (2026), Article A45, Theorem 6. -/
public theorem dimH_hausdorffMeasure_lurothWellApproximableSet_rpow (τ : ℝ)
    (hτ : 0 ≤ τ) :
    dimH (lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) =
        ENNReal.ofReal (1 / (1 + τ)) ∧
      (0 < τ → μH[1 / (1 + τ)] (lurothWellApproximableSet (fun q => ((q : ℝ) ^ τ)⁻¹)) = ∞) := by
  refine ⟨le_antisymm (LurothPower.upper τ hτ) ?_, fun h => (LurothPower.lower h).1⟩
  rcases hτ.eq_or_lt with rfl | h
  · simpa using LurothPower.zero_lower
  · exact (LurothPower.lower h).2

end MetaMathlibExt
