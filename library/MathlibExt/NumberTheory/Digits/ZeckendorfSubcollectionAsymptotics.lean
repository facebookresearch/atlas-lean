/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionIsZeckendorfCollectionPeriodic
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionFundamentalSequenceDivRpowTendsto
import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionMemLStarClosureIffZeckendorfRevBarEq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotic transition from integer counts to reversed real expansions

Duality identifies the count with the integer evaluation of the rounded word. Replacing integer
weights by their geometric equivalents introduces a relative error tending to zero, uniformly
for bounded digits: a fixed initial segment contributes a bounded error, and all later weights
have small relative error. The width factors in the two real reversals cancel exactly.

## References

* [S. Chang, *Distribution of Zeckendorf Expressions* (Proposition 2)][chang2025distribution].
* [S. Chang, *Distribution of Zeckendorf Expressions* (Proposition 3.20)][chang2023distribution].
-/

namespace MetaMathlibExt

open Finset Filter Asymptotics subcollectionLT_eval_eq_eval_bar

private noncomputable def geom (w : ℝ) (u : ℕ →₀ ℕ) : ℝ :=
  ∑ j ∈ u.support, (u j : ℝ) * w⁻¹ ^ j

private theorem cast_eval (H : ℕ → ℕ) (u : ℕ →₀ ℕ) :
    (zeckendorfEval H u : ℝ) = ∑ j ∈ u.support, (u j : ℝ) * (H j : ℝ) := by
  simp [zeckendorfEval, Finsupp.sum]

private theorem reversed_geom_sum {w : ℝ} (hw : 0 < w) {u : ℕ →₀ ℕ} {n : ℕ}
    (hz : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ range n, (zeckendorfRev n u j : ℝ) * w ^ (j + 1) = geom w u * w ^ n := by
  classical
  unfold geom
  rw [← sum_range_reflect]
  have hs : u.support ⊆ range n := fun i hi => mem_range.mpr (lt_of_not_ge fun hn =>
    (Finsupp.mem_support_iff.mp hi) (hz i hn))
  rw [sum_subset hs (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj]), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hin := mem_range.mp hi
  rw [zeckendorfRev_apply, ite_eq_left (by omega), show n - 1 - (n - 1 - i) = i by omega,
    mul_assoc, inv_pow, show w ^ n = w ^ i * w ^ (n - 1 - i + 1) by rw [← pow_add]; congr 1; omega,
    inv_mul_cancel_left₀ (pow_ne_zero _ hw.ne')]

private theorem reversed_geom {L : List ℕ} (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    {Q : ℕ → ℝ} (hq : IsLStarFundamentalSequence L Q) {u : ℕ →₀ ℕ} {n : ℕ}
    (hz : ∀ j, n ≤ j → u j = 0) :
    zeckendorfRealEval Q (zeckendorfRev n u) = geom (Q 0) u * Q 0 ^ n := by
  rw [zeckendorfRealEval, tsum_eq_sum (s := range n) (fun j hj => by
    simp [zeckendorfRev_apply, mem_range.mpr.mt hj])]
  simpa only [← hq.eq_pow hl he] using reversed_geom_sum (hq.pos 0) hz

private theorem weight_error {w a e : ℝ} {H : ℕ → ℕ} (hp : ∀ j, 0 < H j)
    (he : 0 ≤ e) (K M : ℕ) (hs : ∀ j ≥ K, |w⁻¹ ^ j / H j - a| ≤ e)
    (u : ℕ →₀ ℕ) (hu : ∀ j, u j ≤ M) :
    |geom w u - a * zeckendorfEval H u| ≤
      (∑ j ∈ range K, (M : ℝ) * |w⁻¹ ^ j - a * H j|) + e * zeckendorfEval H u := by
  classical
  let err (j : ℕ) := |w⁻¹ ^ j - a * H j|
  have hhigh (j : ℕ) (hj : K ≤ j) : err j ≤ e * H j := by
    have hh : (0 : ℝ) < H j := by exact_mod_cast hp j
    have h := mul_le_mul_of_nonneg_right (hs j hj) hh.le
    rwa [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, sub_mul, div_mul_cancel₀ _ hh.ne'] at h
  have hsmall : ∑ j ∈ u.support, (if j < K then (M : ℝ) * err j else 0) ≤
      ∑ j ∈ range K, (M : ℝ) * err j := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  rw [geom, cast_eval, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ u.support, |(u j : ℝ) * (w⁻¹ ^ j) - a * ((u j : ℝ) * H j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j ∈ u.support, ((if j < K then (M : ℝ) * err j else 0) + e * (u j * (H j : ℝ))) := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm a, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hj : j < K
      · rw [ite_eq_left hj]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hu j)) (abs_nonneg _)).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hj, zero_add, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hhigh j (le_of_not_gt hj)) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; exact add_le_add_left hsmall _

private theorem tendsto_geom_div {w a : ℝ} {H : ℕ → ℕ} (hp : ∀ j, 0 < H j) (ha : 0 < a)
    (hlim : Tendsto (fun j => (H j : ℝ) * w ^ j) atTop (nhds a))
    {u : ℕ → ℕ →₀ ℕ} {M : ℕ} (hu : ∀ᶠ x in atTop, ∀ j, u x j ≤ M)
    (ht : Tendsto (fun x => (zeckendorfEval H (u x) : ℝ)) atTop atTop) :
    Tendsto (fun x => geom w (u x) / zeckendorfEval H (u x)) atTop (nhds a⁻¹) := by
  have hw : Tendsto (fun j : ℕ => w⁻¹ ^ j / H j) atTop (nhds a⁻¹) := by
    convert hlim.inv₀ ha.ne' using 1 with j
    simp [div_eq_mul_inv, mul_comm]
  refine Metric.tendsto_nhds.mpr fun e he => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw (e / 2) (half_pos he))
  let B := ∑ j ∈ range K, (M : ℝ) * |w⁻¹ ^ j - a⁻¹ * H j|
  filter_upwards [hu, ht.eventually_gt_atTop 0, ht.eventually_gt_atTop (B / (e / 2))]
    with x hx hpos hlarge
  have hb := (div_lt_iff₀ (half_pos he)).mp hlarge
  have herr := weight_error hp (half_pos he).le K M (fun j hj => (hK j hj).le) (u x) hx
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  change |geom w (u x) - a⁻¹ * zeckendorfEval H (u x)| ≤ B + _ at herr
  rw [mul_comm a⁻¹] at herr
  linarith

private theorem below_basis_iff {u : ℕ →₀ ℕ} {n : ℕ} :
    AscLexLT u (Finsupp.single n 1) ↔ ∀ j, n ≤ j → u j = 0 := by
  constructor
  · rintro ⟨k, hk, hh⟩ j hj
    by_cases h : n = k
    · subst k
      rcases hj.eq_or_lt with rfl | h
      · simpa using Nat.lt_one_iff.mp (by simpa using hk : u n < 1)
      · simpa [h.ne] using hh j h
    · simp [h] at hk
  · intro h
    exact ⟨n, by simp [h n le_rfl], fun j hj => by simp [h j hj.le, hj.ne']⟩

-- Round by taking the adjacent extrema of the finite initial segment bounded by y.
private theorem zeckendorfBar_cut {L : List ℕ} {x y : ℕ →₀ ℕ} (hx : x ≠ 0)
    (hy : y ∈ periodicZeckendorfCollection L) (hxy : toColex x ≤ toColex y) :
    let E := periodicZeckendorfCollection L
    let b := zeckendorfBar E x
    (∃ p, IsImmediatePredecessor E x p ∧ IsImmediateSuccessor E p b) ∧
      toColex x ≤ toColex b ∧ ∀ z ∈ E, toColex x ≤ toColex z → toColex b ≤ toColex z := by
  let E := periodicZeckendorfCollection L
  have h0 := (Finsupp.toColex_monotone (zero_le : 0 ≤ x)).lt_of_ne (toColex.injective.ne hx.symm)
  have hlo : {z ∈ E | toColex z < toColex x}.Finite :=
    (ZeckendorfReversal.finite_segment L x).subset fun _ h => ⟨h.1, h.2.le⟩
  obtain ⟨p, ⟨hp, hpx⟩, hmax⟩ := Set.exists_max_image _ toColex hlo ⟨0, ⟨[], by simp⟩, h0⟩
  have pred : IsImmediatePredecessor E x p := ⟨hp, asc_iff.mpr hpx, fun z hz h =>
    (hmax z ⟨hz, asc_iff.mp h⟩).eq_or_lt.imp (fun e => toColex.injective e) asc_iff.mpr⟩
  have hhi : {z ∈ E | toColex x ≤ toColex z ∧ toColex z ≤ toColex y}.Finite :=
    (ZeckendorfReversal.finite_segment L y).subset fun _ h => ⟨h.1, h.2.2⟩
  obtain ⟨v, ⟨hv, hxv, hvy⟩, hmin⟩ := Set.exists_min_image _ toColex hhi ⟨y, hy, hxy, le_rfl⟩
  have least (z) (hz : z ∈ E) (hxz : toColex x ≤ toColex z) : toColex v ≤ toColex z := by
    rcases le_or_gt (toColex z) (toColex y) with h | h
    · exact hmin z ⟨hz, hxz, h⟩
    · exact hvy.trans h.le
  have succ : IsImmediateSuccessor E p v := by
    refine ⟨hv, asc_iff.mpr (hpx.trans_le hxv), fun z hz hpz => ?_⟩
    have hxz := le_of_not_gt fun h => (asc_iff.mp hpz).not_ge ((below_pred pred hz).mp h)
    exact (least z hz hxz).eq_or_lt.imp (fun e => toColex.injective e.symm) asc_iff.mpr
  obtain ⟨q, hq, hs⟩ := zeckendorfBar_spec ⟨v, p, pred, succ⟩
  refine ⟨⟨q, hq, hs⟩, le_of_not_gt fun h => (asc_iff.mp hs.2.1).not_ge ((below_pred hq hs.1).mp h),
    fun z hz hxz => ?_⟩
  rcases hs.2.2 z hz (asc_iff.mpr ((asc_iff.mp hq.2.1).trans_le hxz)) with rfl | h
  · exact le_rfl
  · exact (asc_iff.mp h).le

-- In this larger alphabet every original digit fits in a singleton proper block.
private theorem ambient_pair {L : List ℕ} (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0) :
    IsPeriodicZeckendorfPair L [L.sum + 1, L.sum + 1] := by
  refine ⟨hl, he, by simp, by simp, fun u hu => ?_, fun h => ?_⟩
  · refine ⟨u.support.toList.map (fun j => (Finsupp.single j (u j), j, j + 1)), ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      have hd := periodicZeckendorfCollection_digit_le_sum hu j
      refine ⟨by simp, by simp, Or.inr ⟨?_, ?_, ?_⟩⟩
      · ext i
        by_cases h : j < i <;> simp [h, periodicTheta_apply]
      · simpa [periodicTheta_apply] using Nat.lt_succ_of_le hd
      · ext i
        simp
    · exact List.pairwise_map.mpr (u.support.nodup_toList.imp fun h => by dsimp only; omega)
    · rw [List.map_map]
      exact u.sum_single.symm.trans (Finset.sum_map_toList _ _).symm
  · have hbad := periodicZeckendorfCollection_digit_le_sum (h (periodicTheta_mem one_pos)) 0
    simp [periodicTheta_apply] at hbad

-- Test closure by the fixed-point characterization in a larger alphabet. For finite words,
-- closure membership is membership: an infinite maximal tail cannot end in zeros.
private theorem zeckendorfRev_mem_lStarCollection {L : List ℕ} (hl : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {n : ℕ} {u : ℕ →₀ ℕ} (hu : u ∈ periodicZeckendorfCollection L)
    (hz : ∀ j, n ≤ j → u j = 0) (hne : ⇑(zeckendorfRev n u) ≠ 0) :
    ⇑(zeckendorfRev n u) ∈ lStarCollection L := by
  let x := zeckendorfRev n u
  have hm : ⇑x ∈ lStarCollection [L.sum + 1, L.sum + 1] := by
    apply mem_lStarCollection_of_forall_tail hne
    intro b
    refine ⟨b, le_rfl, ?_, fun i hi hi' => (hi.not_gt hi').elim⟩
    have hb : x b ≤ L.sum := by
      rw [show x = zeckendorfRev n u from rfl, zeckendorfRev_apply]
      split
      · exact periodicZeckendorfCollection_digit_le_sum hu _
      · exact Nat.zero_le _
    simpa [maxLStarBlock] using Nat.lt_succ_of_le hb
  have hnu : u ≠ 0 := by rintro rfl; exact hne (by ext i; simp [zeckendorfRev_apply])
  have hn : 1 ≤ n := by
    by_contra! hn
    exact hnu (Finsupp.ext fun j => hz j (by omega))
  have hpred := (isZeckendorfCollection_periodic L hl he).2 n hn
  have hle := (below_pred hpred hu).mp (asc_iff.mp (below_basis_iff.mpr hz))
  have hfix := (zeckendorfRevBar_zeckendorfRev_of_support hl he hnu hn hz).1
    (hle.eq_or_lt.imp (fun e => toColex.injective e) asc_iff.mpr)
  rw [zeckendorfBar_eq_of_mem_periodic hu hnu] at hfix
  rcases (mem_lStarClosure_iff_zeckendorfRevBar_eq (ambient_pair hl he) hm).mpr hfix with
    hx | ⟨b, I, hI, hends, htail⟩
  · exact hx
  · have hperiod : n ≤ L.length * n := Nat.le_mul_of_pos_left _ (by omega)
    have h := htail (b + L.length * n) (Nat.le_add_right _ _)
    change zeckendorfRev n u _ = _ at h
    rw [zeckendorfRev_apply, ite_eq_right (by omega), maxLStarBlock_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, Nat.mul_mod_right] at h
    exact (he h.symm).elim

private theorem scaled_growth {H : ℕ → ℕ} {a φ s : ℝ} (hφ : 1 < φ) (hs : s < 1)
    (hb : (fun n : ℕ => (H n : ℝ) - a * φ ^ n) =O[atTop] (fun n : ℕ => φ ^ ((n : ℝ) * s))) :
    Tendsto (fun n => (H n : ℝ) * φ⁻¹ ^ n) atTop (nhds a) := by
  have hφ0 := zero_lt_one.trans hφ
  have hsmall : φ ^ s / φ < 1 := (div_lt_one hφ0).mpr (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hφ hs)
  obtain ⟨C, hC⟩ := hb.bound
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ φ ^ s / φ)
    hsmall).const_mul C
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hC] with n hn
  have hn' := mul_le_mul_of_nonneg_right hn (pow_nonneg (inv_nonneg.mpr hφ0.le) n)
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hφ0 _)] at hn'
  rw [Real.norm_eq_abs, show (H n : ℝ) * φ⁻¹ ^ n - a = ((H n : ℝ) - a * φ ^ n) * φ⁻¹ ^ n by
    rw [sub_mul, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hφ0.ne'), mul_one],
    abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hφ0) _), div_eq_mul_inv, mul_pow, ← mul_assoc]
  simpa only [mul_comm (n : ℝ), Real.rpow_mul_natCast hφ0.le] using hn'

-- The maximal word below Hₙ has value Hₙ − H₀. With geometric weights its reversal
-- therefore tends to mass one. Strict monotonicity of that mass identifies the base.
private theorem weight_of_growth {L : List ℕ} (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    {H : ℕ → ℕ} (hm : StrictMono H) (hp : ∀ n, 0 < H n)
    (hb : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    {Q : ℕ → ℝ} (hq : IsLStarFundamentalSequence L Q) {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hw' : w < 1) (ht : Tendsto (fun n => (H n : ℝ) * w ^ n) atTop (nhds a)) : Q 0 = w := by
  let v := fun n => zeckendorfEval H (periodicTheta L n)
  obtain ⟨hE, hθ⟩ := isZeckendorfCollection_periodic L hl he
  have hrec := ((existsUnique_zeckendorf_fundamentalSequence hE _ hθ).2 H hm hp hb).1
  have hv : ∀ᶠ n : ℕ in atTop, (v n : ℝ) = H n - (H 0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast (Nat.add_comm _ _).trans (hrec n hn).symm))
  have htop : Tendsto (fun n => (v n : ℝ)) atTop atTop := by
    have hH : Tendsto (fun n => (H n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hv, hH.eventually_ge_atTop (k + H 0)] with n h hn
    linarith
  have ht0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hw.le hw').const_mul (H 0 : ℝ)
  have hvt : Tendsto (fun n => (v n : ℝ) * w ^ n) atTop (nhds a) := by
    simpa only [mul_zero, sub_zero] using (ht.sub ht0).congr' (hv.mono fun n h => by
      simp only [h, sub_mul])
  have hg := tendsto_geom_div hp ha ht ((eventually_ge_atTop 1).mono fun n hn =>
    periodicZeckendorfCollection_digit_le_sum (periodicTheta_mem (L := L) hn)) htop
  let D := maxLStarBlock L 0
  have hsum : HasSum (fun i => (D i : ℝ) * w ^ (i + 1)) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (Nat.cast_nonneg (D i))
      (pow_nonneg hw.le (i + 1))) 1).mpr
    have hprod := hg.mul hvt
    rw [inv_mul_cancel₀ ha.ne'] at hprod
    refine hprod.congr' ((htop.eventually_gt_atTop 0).mono fun n hn => ?_)
    change geom w (periodicTheta L n) / (v n : ℝ) * ((v n : ℝ) * w ^ n) = _
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne', ← reversed_geom_sum hw (fun j hj => by
      rw [periodicTheta_apply, ite_eq_right (not_lt.mpr hj)])]
    refine sum_congr rfl fun i hi => ?_
    have hin := mem_range.mp hi
    simp [D, zeckendorfRev_apply, hin, periodicTheta_apply, show n - 1 - i < n by omega,
      show n - 1 - (n - 1 - i) = i by omega, maxLStarBlock]
  have hqsum : HasSum (fun i => (D i : ℝ) * Q 0 ^ (i + 1)) 1 := by
    simpa only [← hq.eq_pow hl he, pow_zero, D] using (hq.maxBlock hl he 0).1
  have uniq {s t : ℝ} (hs : 0 < s) (hst : s < t)
      (S : HasSum (fun i => (D i : ℝ) * s ^ (i + 1)) 1)
      (T : HasSum (fun i => (D i : ℝ) * t ^ (i + 1)) 1) : False := by
    have hD : (0 : ℝ) < D 0 := by simpa [D, maxLStarBlock] using Nat.pos_of_ne_zero he
    have hlt := S.summable.tsum_lt_tsum (g := fun i => (D i : ℝ) * t ^ (i + 1))
      (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hst.le _) (Nat.cast_nonneg _))
      (i := 0) (by simpa using mul_lt_mul_of_pos_left hst hD) T.summable
    simp only [S.tsum_eq, T.tsum_eq, lt_self_iff_false] at hlt
  exact le_antisymm (le_of_not_gt fun h => uniq hw h hsum hqsum)
    (le_of_not_gt fun h => uniq (hq.pos 0) h hqsum hsum)

/-- **Positive limit at the real expansion weight.** Let $L$ have length at least two and
nonzero head, let $Q$ be fundamental for its real collection, and let $H$ be strictly increasing
and positive with bijective integer evaluation. Then $H_n Q_0^n$ has a positive limit.

Source: Local identification of the growth root for [S. Chang, *Distribution of Zeckendorf
Expressions* (arXiv:2308.12872, Proposition 3.20)][chang2023distribution]; journal
[Proposition 2][chang2025distribution]. -/
public theorem exists_pos_tendsto_mul_zeckendorfWeight {L : List ℕ} (hl : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {H : ℕ → ℕ} (hm : StrictMono H) (hp : ∀ n, 0 < H n)
    (hb : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    {Q : ℕ → ℝ} (hq : IsLStarFundamentalSequence L Q) :
    ∃ a > 0, Tendsto (fun n => (H n : ℝ) * Q 0 ^ n) atTop (nhds a) := by
  have pair := ambient_pair hl he
  obtain ⟨hE, hθ⟩ := isZeckendorfCollection_periodic _ pair.two_le_length' pair.head_ne_zero'
  obtain ⟨R, ⟨hm', hp', hb'⟩, _⟩ := (existsUnique_zeckendorf_fundamentalSequence hE _ hθ).1
  obtain ⟨a, a', φ, φ', s, ha, _, hφ, _, _, hs, hg, _, _⟩ := fundamentalSequence_div_rpow_tendsto
    _ _ hl he pair.two_le_length' pair.head_ne_zero' pair.ssubset hm hp hb hm' hp' hb'
  have ht := scaled_growth hφ hs hg
  have hw := weight_of_growth hl he hm hp hb hq ha (inv_pos.mpr (zero_lt_one.trans hφ))
    (inv_lt_one_of_one_lt₀ hφ) ht
  exact ⟨a, ha, hw ▸ ht⟩

private theorem rounded_value {L : List ℕ} (hl : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    {Q : ℕ → ℝ} (hq : IsLStarFundamentalSequence L Q) {u : ℕ →₀ ℕ} (hu : u ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hz : ∀ j, n ≤ j → u j = 0) :
    zeckendorfRealEval Q (zeckendorfRevBar L (zeckendorfRev n u)) =
      geom (Q 0) (zeckendorfBar (periodicZeckendorfCollection L) u) * Q 0 ^ n := by
  let b := zeckendorfBar (periodicZeckendorfCollection L) u
  let t : ℕ →₀ ℕ := Finsupp.single n 1
  obtain ⟨hE, hpred⟩ := isZeckendorfCollection_periodic L hl he
  have htop := asc_iff.mp (below_basis_iff.mpr hz)
  obtain ⟨⟨p, _, hs⟩, hub, hmin⟩ := zeckendorfBar_cut hu (hE.2.1 n) htop.le
  obtain ⟨hleft, hright⟩ := zeckendorfRevBar_zeckendorfRev_of_support hl he hu hn hz
  rcases le_or_gt (toColex u) (toColex (periodicTheta L n)) with h | h
  · rw [hleft (h.eq_or_lt.imp (fun e => toColex.injective e) asc_iff.mpr)]
    apply reversed_geom hl he hq
    exact below_basis_iff.mp (asc_iff.mpr
      ((hmin _ (hpred n hn).1 h).trans_lt (asc_iff.mp (hpred n hn).2.1)))
  · have hbt : b = t := by
      apply toColex.injective
      refine le_antisymm (hmin _ (hE.2.1 n) htop.le) (le_of_not_gt fun hlt => ?_)
      exact (h.trans_le hub).not_ge ((below_pred (hpred n hn) hs.1).mp hlt)
    rw [hright (asc_iff.mpr h)]
    change zeckendorfRealEval Q _ = geom (Q 0) b * _
    rw [hbt, show geom (Q 0) t = (Q 0)⁻¹ ^ n by simp [geom, t], inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (hq.pos 0).ne')]
    exact (hq.maxBlock hl he 0).1.tsum_eq.trans (pow_zero _)

private theorem delta_geom {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L')
    {Q Q' : ℕ → ℝ} (hq : IsLStarFundamentalSequence L Q) (hq' : IsLStarFundamentalSequence L' Q')
    {u : ℕ →₀ ℕ} (hu : u ∈ periodicZeckendorfCollection L') (hne : u ≠ 0) :
    let n := u.support.sup (· + 1)
    zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' (zeckendorfRev n u)) =
      geom (Q 0) (zeckendorfBar (periodicZeckendorfCollection L) u) /
        geom (Q' 0) u ^ Real.logb (Q' 0) (Q 0) := by
  let n := u.support.sup (· + 1)
  let r := zeckendorfRev n u
  obtain ⟨k, hk, hk'⟩ := exists_mem_eq_sup u.support (Finsupp.support_nonempty_iff.mpr hne) (· + 1)
  have hn : n = k + 1 := hk'
  have hz (j : ℕ) (hj : n ≤ j) : u j = 0 := Finsupp.notMem_support_iff.mp fun hj' => by
    have hjn : j + 1 ≤ n := Finset.le_sup (f := (· + 1)) hj'
    omega
  have hr : r 0 ≠ 0 := by simpa [r, zeckendorfRev_apply, hn] using Finsupp.mem_support_iff.mp hk
  have hm := zeckendorfRev_mem_lStarCollection hp.two_le_length' hp.head_ne_zero' hu hz
    (fun h => hr (congrFun h 0))
  have hy : Q' 0 ≤ zeckendorfRealEval Q' r := by
    rw [zeckendorfRealEval, tsum_eq_sum (s := range n) (fun j hj => by
      simp [r, zeckendorfRev_apply, mem_range.mpr.mt hj])]
    refine le_trans ?_ (single_le_sum (f := fun j => (r j : ℝ) * Q' j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hq'.pos j).le) (mem_range.mpr (by omega : 0 < n)))
    exact le_mul_of_one_le_left (hq'.pos 0).le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr)
  have hd := (zeckendorfDeltaStar_lt_add_fundamental hp hq hq' hm hy
    (m := zeckendorfGenericExponent Q Q') (Nat.le_succ _)).1
  have hnum := rounded_value hp.two_le_length hp.head_ne_zero hq hne (by omega : 1 ≤ n) hz
  have hden := reversed_geom hp.two_le_length' hp.head_ne_zero' hq' hz
  have hw := hq'.mem_Ioo 0
  let g := Real.logb (Q' 0) (Q 0)
  have hpow : (Q' 0 ^ n) ^ g = Q 0 ^ n := by
    rw [← Real.rpow_natCast_mul hw.1.le, mul_comm, Real.rpow_mul_natCast hw.1.le,
      Real.rpow_logb hw.1 hw.2.ne (hq.pos 0)]
  have hg0 : 0 ≤ geom (Q' 0) u := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (inv_nonneg.mpr hw.1.le) i)
  change zeckendorfDeltaStar L L' Q Q' (zeckendorfRealEval Q' r) = _
  rw [hd, hnum, hden, Real.mul_rpow hg0 (pow_nonneg hw.1.le n), hpow,
    mul_div_mul_right _ _ (pow_ne_zero _ (hq.pos 0).ne')]

private theorem count_data {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L')
    {H H' : ℕ → ℕ} (hm : StrictMono H) (hpos : ∀ j, 0 < H j)
    (hb : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hm' : StrictMono H') (hpos' : ∀ j, 0 < H' j)
    (hb' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ)
    {u : ℕ → ℕ →₀ ℕ} (hu : ∀ x, u x ∈ periodicZeckendorfCollection L' ∧
      zeckendorfEval H' (u x) = x) :
    let E := periodicZeckendorfCollection L
    let b := fun x => zeckendorfBar E (u x)
    (∀ᶠ x in atTop, u x ≠ 0 ∧ b x ∈ E ∧ zeckendorfEval H (b x) = subcollectionCount E H' x) ∧
      Tendsto (fun x => zeckendorfEval H (b x)) atTop atTop := by
  let E := periodicZeckendorfCollection L
  let b := fun x => zeckendorfBar E (u x)
  obtain ⟨hE, hθ⟩ := isZeckendorfCollection_periodic L hp.two_le_length hp.head_ne_zero
  obtain ⟨hE', hθ'⟩ := isZeckendorfCollection_periodic L' hp.two_le_length' hp.head_ne_zero'
  have hcut : ∀ᶠ x in atTop, u x ≠ 0 ∧ (∃ p, IsImmediatePredecessor E (u x) p ∧
      IsImmediateSuccessor E p (b x)) ∧ toColex (u x) ≤ toColex (b x) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx0 : u x ≠ 0 := fun h => hx.ne' (by simpa [h, zeckendorfEval] using (hu x).2.symm)
    let n := (u x).support.sup (· + 1)
    have hz (j : ℕ) (hj : n ≤ j) : u x j = 0 := Finsupp.notMem_support_iff.mp fun hj' => by
      have hle : j + 1 ≤ n := Finset.le_sup (f := (· + 1)) hj'
      omega
    obtain ⟨h, hle, _⟩ := zeckendorfBar_cut hx0 (hE.2.1 n) (asc_iff.mp (below_basis_iff.mpr hz)).le
    exact ⟨hx0, h, hle⟩
  constructor
  · filter_upwards [hcut] with x hx
    obtain ⟨p, hc, hs⟩ := hx.2.1
    refine ⟨hx.1, hs.1, ?_⟩
    conv_rhs => rw [← (hu x).2]
    exact (subcollectionCount_eval_eq_eval_bar hE hE' hp.subset hm hpos hb hm' hpos' hb'
      (hu x).1 hc hs).symm
  · apply tendsto_atTop.mpr
    intro k
    obtain ⟨z, hz, heq⟩ := hb.surjOn (Set.mem_univ k)
    filter_upwards [hcut, eventually_gt_atTop (zeckendorfEval H' z)] with x hx hzx
    obtain ⟨p, hc, hs⟩ := hx.2.1
    have ho := ((existsUnique_zeckendorf_fundamentalSequence hE' _ hθ').2 H' hm' hpos' hb').2
    have ho' := ((existsUnique_zeckendorf_fundamentalSequence hE _ hθ).2 H hm hpos hb).2
    have hlt := (ho z (hp.subset hz) (u x) (hu x).1).mpr ((hu x).2.symm ▸ hzx)
    exact heq ▸ ((ho' z hz (b x) hs.1).mp (asc_iff.mpr ((asc_iff.mp hlt).trans_le hx.2.2))).le

/-- **Transition from the subcollection count to $\delta^\ast$.** Let $L$ and $\tilde L$ form a
periodic Zeckendorf pair, with periodic Zeckendorf collections $E \subsetneq \tilde E$, and let
$Q$ and $\tilde Q$ be fundamental sequences of the $L^*$-collection $E^*$ and the
$\tilde L^*$-collection $\tilde E^*$. Put $\omega = Q_0$, $\tilde\omega = \tilde Q_0$ and
$\gamma = \log_{\tilde\omega} \omega$, and let $\delta^*$ be the function determined by $L$,
$\tilde L$, $Q$ and $\tilde Q$. Let $H$ and $\tilde H$ be strictly increasing sequences of
positive integers such that $\mu \mapsto \sum_k \mu_k H_k$ is a bijection from $E$ onto
$\mathbb N$ and $\mu \mapsto \sum_k \mu_k \tilde H_k$ is a bijection from $\tilde E$ onto
$\mathbb N$, and suppose $H_n \omega^n \to \alpha$ and
$\tilde H_n \tilde\omega^n \to \tilde\alpha$ as $n \to \infty$. For each natural number $x$ let
$\mu_x \in \tilde E$ satisfy $\sum_k (\mu_x)_k \tilde H_k = x$, let $n_x$ be one more than the
largest index in the support of $\mu_x$ ($n_x = 0$ if $\mu_x = 0$), and let $z(x)$ be the number
of natural numbers $n < x$ of the form $\sum_k \mu_k \tilde H_k$ with $\mu \in E$. Then, as
$x \to \infty$ through the natural numbers, $z(x) / x^\gamma$ is asymptotically equivalent to
$\delta^*(y_x) \, \alpha / \tilde\alpha^\gamma$, where $y_x = \sum_k \rho_k \tilde Q_k$ and
$\rho = \operatorname{rev}_{n_x}(\mu_x)$ lists the first $n_x$ entries of $\mu_x$ in reverse order.

Indices are zero-based.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Proposition 2 (`integers-2025-A25-prop-2`). -/
public theorem isEquivalent_subcollectionCount_div_rpow_deltaStar {L L' : List ℕ}
    (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ} (hQ : IsLStarFundamentalSequence L Q)
    (hQ' : IsLStarFundamentalSequence L' Q') {H H' : ℕ → ℕ} (hmono : StrictMono H)
    (hpos : ∀ k, 0 < H k)
    (hbij : Set.BijOn (zeckendorfEval H) (periodicZeckendorfCollection L) Set.univ)
    (hmono' : StrictMono H') (hpos' : ∀ k, 0 < H' k)
    (hbij' : Set.BijOn (zeckendorfEval H') (periodicZeckendorfCollection L') Set.univ) {α α' : ℝ}
    (hα : Filter.Tendsto (fun n => (H n : ℝ) * Q 0 ^ n) Filter.atTop (nhds α))
    (hα' : Filter.Tendsto (fun n => (H' n : ℝ) * Q' 0 ^ n) Filter.atTop (nhds α'))
    {μ : ℕ → ℕ →₀ ℕ}
    (hμ : ∀ x, μ x ∈ periodicZeckendorfCollection L' ∧ zeckendorfEval H' (μ x) = x) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℕ => (subcollectionCount (periodicZeckendorfCollection L) H' x : ℝ) /
        (x : ℝ) ^ Real.logb (Q' 0) (Q 0))
      (fun x : ℕ => zeckendorfDeltaStar L L' Q Q'
          (zeckendorfRealEval Q' (zeckendorfRev ((μ x).support.sup (· + 1)) (μ x))) *
        (α / α' ^ Real.logb (Q' 0) (Q 0))) := by
  let E := periodicZeckendorfCollection L
  let b := fun x => zeckendorfBar E (μ x)
  let g := Real.logb (Q' 0) (Q 0)
  obtain ⟨a, ha, hlim⟩ := exists_pos_tendsto_mul_zeckendorfWeight hp.two_le_length
    hp.head_ne_zero hmono hpos hbij hQ
  obtain ⟨a', ha', hlim'⟩ := exists_pos_tendsto_mul_zeckendorfWeight hp.two_le_length'
    hp.head_ne_zero' hmono' hpos' hbij' hQ'
  have hapos : 0 < α := tendsto_nhds_unique hlim hα ▸ ha
  have hapos' : 0 < α' := tendsto_nhds_unique hlim' hα' ▸ ha'
  obtain ⟨hc, ht⟩ := count_data hp hmono hpos hbij hmono' hpos' hbij' hμ
  have hB : Tendsto (fun x => geom (Q 0) (b x) / zeckendorfEval H (b x)) atTop (nhds α⁻¹) :=
    tendsto_geom_div hpos hapos hα (hc.mono fun _ h => periodicZeckendorfCollection_digit_le_sum
      h.2.1) (tendsto_natCast_atTop_atTop.comp ht)
  have hX : Tendsto (fun x => geom (Q' 0) (μ x) / x) atTop (nhds α'⁻¹) := by
    have htop : Tendsto (fun x => (zeckendorfEval H' (μ x) : ℝ)) atTop atTop := by
      simpa only [(hμ _).2] using (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := tendsto_geom_div hpos' hapos' hα' (Eventually.of_forall fun x =>
      periodicZeckendorfCollection_digit_le_sum (hμ x).1) htop
    simpa only [(hμ _).2] using h
  have hpow := hX.rpow_const (p := g) (Or.inl (inv_ne_zero hapos'.ne'))
  have hh := (hB.div hpow (Real.rpow_pos_of_pos (inv_pos.mpr hapos') g).ne').mul_const
    (α / α' ^ g)
  have heq : α⁻¹ / (α'⁻¹ ^ g) * (α / α' ^ g) = 1 := by
    rw [Real.inv_rpow hapos'.le]
    field_simp [hapos.ne', (Real.rpow_pos_of_pos hapos' g).ne']
  rw [heq] at hh
  apply IsEquivalent.symm
  apply isEquivalent_of_tendsto_one
  refine hh.congr' ?_
  filter_upwards [hc] with x hx
  have hnon : 0 ≤ geom (Q' 0) (μ x) := sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (hQ'.pos 0).le) i)
  change geom (Q 0) (b x) / zeckendorfEval H (b x) / (geom (Q' 0) (μ x) / x) ^ g * _ = _
  simp only [Pi.div_apply, delta_geom hp hQ hQ' (hμ x).1 hx.1,
    Real.div_rpow hnon (Nat.cast_nonneg x)]
  change _ = geom (Q 0) (b x) / geom (Q' 0) (μ x) ^ g * (α / α' ^ g) /
    ((subcollectionCount E H' x : ℝ) / (x : ℝ) ^ g)
  rw [← hx.2.2]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end MetaMathlibExt
