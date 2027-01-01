/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.ZeckendorfDeltaStar
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.List.GetD

/-!
# Moving a unit towards the leading digit

For the periodic word consisting of `N - 1` ones and a zero, every tail of an admissible
expansion is strictly below the maximal word. This also holds after the move. The ratio
strictly increases, including in base three.
-/

namespace MetaMathlibExt

namespace DeltaStarShift

private abbrev word (N : ℕ) := List.replicate (N - 1) 1 ++ [0]
private abbrev radix (N : ℕ) := List.replicate N (N - 1)

variable {N : ℕ} {x : ℕ → ℕ} {i j k b : ℕ}

private theorem word_length (hN : 3 ≤ N) : (word N).length = N := by
  simp only [word, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem digit (h : i < N) : (word N).getD i 0 = if i < N - 1 then 1 else 0 := by
  unfold word
  split
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_replicate _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate,
      show i - (N - 1) = 0 by omega]
    rfl

private theorem maximal (hN : 3 ≤ N) (hi : i ≤ j) :
    maxLStarBlock (word N) i j = if (j - i) % N < N - 1 then 1 else 0 := by
  rw [maxLStarBlock_of_le hi, word_length hN, digit (Nat.mod_lt _ (by omega))]

private def Below (N : ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ k, b ≤ k ∧ x k < maxLStarBlock (word N) b k ∧
    ∀ t, b ≤ t → t < k → x t = maxLStarBlock (word N) b t

-- A tail starting partway through a proper block is still strictly smaller. In a nonzero
-- phase the next periodic zero occurs earlier than the first zero of a fresh block.
private theorem below_inside (hN : 3 ≤ N) (hib : i ≤ b) (hbk : b ≤ k)
    (hk : x k < maxLStarBlock (word N) i k)
    (hp : ∀ t, i ≤ t → t < k → x t = maxLStarBlock (word N) i t) : Below N x b := by
  let d := (b - i) % N
  have hd : d < N := Nat.mod_lt _ (by omega)
  have phase (t : ℕ) (ht : b ≤ t) : (t - i) % N = (d + (t - b)) % N := by
    rw [Nat.mod_add_mod, show b - i + (t - b) = t - i by omega]
  by_cases h : d = 0
  · have he (t : ℕ) (ht : b ≤ t) : maxLStarBlock (word N) i t = maxLStarBlock (word N) b t := by
      rw [maximal hN (hib.trans ht), maximal hN ht, phase t ht, h, zero_add]
    exact ⟨k, hbk, hk.trans_eq (he k hbk), fun t ht htk =>
      (hp t (hib.trans ht) htk).trans (he t ht)⟩
  let r := b + (N - 1 - d)
  have hr : b ≤ r := by dsimp [r]; omega
  have hr' : d + (r - b) = N - 1 := by dsimp [r]; omega
  have fresh (t : ℕ) (ht : b ≤ t) (htr : t ≤ r) : maxLStarBlock (word N) b t = 1 := by
    rw [maximal hN ht, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  refine ⟨min r k, le_min hr hbk, ?_, ?_⟩
  · rw [fresh _ (le_min hr hbk) (min_le_left _ _)]
    rcases lt_or_ge r k with hrk | hkr
    · rw [min_eq_left hrk.le, hp r (hib.trans hr) hrk, maximal hN (hib.trans hr),
        phase r hr, hr', Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
      decide
    · rw [min_eq_right hkr]
      rw [maximal hN (hib.trans hbk)] at hk
      split at hk <;> omega
  · intro t hbt ht
    obtain ⟨htr, htk⟩ := lt_min_iff.mp ht
    rw [fresh t hbt htr.le, hp t (hib.trans hbt) htk, maximal hN (hib.trans hbt),
      phase t hbt, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]

private theorem below_zero (hN : 3 ≤ N) (hz : x b = 0) : Below N x b := by
  refine ⟨b, le_rfl, ?_, fun _ h h' => (h'.not_ge h).elim⟩
  rw [hz, maximal hN le_rfl, Nat.sub_self, Nat.zero_mod, ite_eq_left (by omega)]
  decide

private theorem below_all (hN : 3 ≤ N) {I : Set (ℕ × ℕ)}
    (hI : IsLStarBlockSum (word N) I x) (b : ℕ) : Below N x b := by
  by_cases h : ∃ p ∈ I, b ∈ Set.Icc p.1 p.2
  · obtain ⟨p, hp, hb⟩ := h
    exact below_inside hN hb.1 hb.2 (hI.2.2.1 p hp).2 (hI.2.2.1 p hp).1
  exact below_zero hN (hI.2.2.2 b fun p hp hbp => h ⟨p, hp, hbp⟩)

private abbrev move (x : ℕ → ℕ) (j : ℕ) := x + Pi.single j 1 - Pi.single (j + 1) 1

private theorem unchanged (x : ℕ → ℕ) (h : b ≠ j) (h' : b ≠ j + 1) : move x j b = x b := by
  simp [move, h, h']

private theorem below_move (hN : 3 ≤ N) {I : Set (ℕ × ℕ)}
    (hI : IsLStarBlockSum (word N) I x) (hp : (i, j) ∈ I) (hx : x (j + 1) = 1)
    (b : ℕ) : Below N (move x j) b := by
  have after (s : ℕ) (hs : j + 1 < s) : Below N (move x j) s := by
    obtain ⟨k, hsk, hk, he⟩ := below_all hN hI s
    exact ⟨k, hsk, by rwa [unchanged x (by omega) (by omega)], fun t ht htk => by
      rw [unchanged x (by omega) (by omega), he t ht htk]⟩
  have hz : move x j (j + 1) = 0 := by simp [move, hx]
  rcases lt_trichotomy b (j + 1) with hb | rfl | hb
  · by_cases hbi : b < i
    · by_cases h : ∃ p ∈ I, b ∈ Set.Icc p.1 p.2
      · obtain ⟨p, hmem, hl, hu⟩ := h
        have hpi : p.2 < i := by
          by_contra! hge
          have hne : p ≠ (i, j) := by rintro rfl; exact hbi.not_ge hl
          exact Set.disjoint_left.mp (hI.2.1 hmem hp hne) ⟨hl.trans hbi.le, hge⟩
            ⟨le_rfl, hI.1 _ hp⟩
        have hij : i ≤ j := hI.1 _ hp
        obtain ⟨he, hk⟩ := hI.2.2.1 p hmem
        apply below_inside hN hl hu
        · rwa [unchanged x (by omega) (by omega)]
        · intro t ht ht'
          rw [unchanged x (by omega) (by omega), he t ht ht']
      · apply below_zero hN
        have hij : i ≤ j := hI.1 _ hp
        rw [unchanged x (by omega) (by omega)]
        exact hI.2.2.2 b fun p hp' hbp => h ⟨p, hp', hbp⟩
    have hib := le_of_not_gt hbi
    have he : ∀ t, i ≤ t → t ≤ j → move x j t = maxLStarBlock (word N) i t := by
      intro t ht ht'
      rcases ht'.eq_or_lt with rfl | hlt
      · have hk : x t < maxLStarBlock (word N) i t := (hI.2.2.1 _ hp).2
        rw [maximal hN ht] at hk ⊢
        simp only [move, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (Nat.ne_of_lt (Nat.lt_succ_self t)), Nat.sub_zero]
        split at hk <;> split <;> omega
      · rw [unchanged x hlt.ne (by omega)]
        exact (hI.2.2.1 _ hp).1 t ht hlt
    -- If the new zero is a periodic zero, continue the block through the next tail.
    by_cases hzero : maxLStarBlock (word N) i (j + 1) = 0
    · have hmod : (j + 1 - i) % N = N - 1 := by
        have := Nat.mod_lt (j + 1 - i) (show 0 < N by omega)
        rw [maximal hN (by omega)] at hzero
        split at hzero <;> omega
      have reset (t : ℕ) (ht : j + 2 ≤ t) :
          maxLStarBlock (word N) i t = maxLStarBlock (word N) (j + 2) t := by
        have heq : (t - i) % N = (t - (j + 2)) % N := by
          rw [show t - i = (j + 1 - i) + (1 + (t - (j + 2))) by omega,
            ← Nat.mod_add_mod, hmod, ← add_assoc, Nat.sub_add_cancel (by omega),
            Nat.add_mod_left]
        rw [maximal hN (by omega), maximal hN ht, heq]
      obtain ⟨k, hsk, hk, ht⟩ := after (j + 2) (by omega)
      apply below_inside hN hib (k := k) (by omega)
      · rwa [reset k hsk]
      · intro t hit htk
        rcases lt_trichotomy t (j + 1) with h | rfl | h
        · exact he t hit (by omega)
        · exact hz.trans hzero.symm
        · rw [reset t h, ht t h htk]
    · exact below_inside hN hib hb.le (hz.trans_lt (Nat.pos_of_ne_zero hzero))
        (fun t ht ht' => he t ht (by omega))
  · exact below_zero hN hz
  · exact after b hb

open Finset

variable {Q R : ℕ → ℝ}

-- The maximal block has value one. Its tail after one period is the maximal block
-- starting at `L.length`, so the finite prefix determines the characteristic equation.
private theorem weights_and_sum {L : List ℕ} (hL : 2 ≤ L.length) (he : L.getD 0 0 ≠ 0)
    (hQ : IsLStarFundamentalSequence L Q) :
    (∀ k, Q k = Q 0 ^ (k + 1)) ∧
      1 = ∑ k ∈ range L.length, (L.getD k 0 : ℝ) * Q 0 ^ (k + 1) + Q 0 ^ L.length := by
  have hg := hQ.eq_pow hL he
  refine ⟨hg, ?_⟩
  have hs := (hQ.maxBlock hL he 0).1
  rw [pow_zero] at hs
  have ht : (fun i => (maxLStarBlock L 0 (i + L.length) : ℝ) * Q (i + L.length)) =
      fun i => Q 0 ^ L.length * ((maxLStarBlock L 0 i : ℝ) * Q i) := by
    funext i
    simp only [maxLStarBlock, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right,
      hg (i + L.length), hg i]
    ring
  have h := hs.summable.sum_add_tsum_nat_add L.length
  rw [ht, tsum_mul_left, hs.tsum_eq, mul_one] at h
  refine h.symm.trans (congrArg (· + Q 0 ^ L.length) (sum_congr rfl fun i hi => ?_))
  rw [maxLStarBlock_of_le (Nat.zero_le _), Nat.sub_zero, Nat.mod_eq_of_lt (mem_range.mp hi), hg i]

private theorem weights (hN : 3 ≤ N) (hQ : IsLStarFundamentalSequence (word N) Q) :
    (∀ k, Q k = Q 0 ^ (k + 1)) ∧ 1 / 2 < Q 0 ∧ Q 0 ≤ 2 / 3 := by
  have hhead : (word N).getD 0 0 ≠ 0 := by
    rw [digit (by omega), ite_eq_left (by omega)]
    decide
  obtain ⟨hg, hs⟩ := weights_and_sum (by rw [word_length hN]; omega) hhead hQ
  rw [word_length hN] at hs
  have hsum : 1 = ∑ k ∈ range N, Q 0 ^ (k + 1) := by
    rw [hs, ← Nat.sub_add_cancel (show 1 ≤ N by omega), sum_range_succ, sum_range_succ,
      Nat.sub_add_cancel (by omega), digit (by omega), ite_eq_right (by omega), Nat.cast_zero,
      zero_mul, add_zero]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [digit (by omega), ite_eq_left hk', Nat.cast_one, one_mul]
  have hpos := hQ.pos 0
  refine ⟨hg, ?_, ?_⟩
  · simp only [pow_succ, ← sum_mul] at hsum
    have h := geom_sum_mul_neg (Q 0) N
    nlinarith only [congrArg (· * (1 - Q 0)) hsum, congrArg (· * Q 0) h,
      mul_pos (pow_pos hpos N) hpos]
  · have h := sum_le_sum_of_subset_of_nonneg (f := fun k => Q 0 ^ (k + 1))
      (range_mono (show 2 ≤ N by omega)) (fun _ _ _ => by positivity)
    rw [← hsum] at h
    norm_num [sum_range_succ] at h
    nlinarith

private theorem radix_weights (hN : 3 ≤ N) (hR : IsLStarFundamentalSequence (radix N) R) :
    (∀ k, R k = R 0 ^ (k + 1)) ∧ (N : ℝ) * R 0 = 1 := by
  have hhead : (radix N).getD 0 0 ≠ 0 := by
    rw [List.getD_replicate _ (by omega)]; omega
  obtain ⟨hg, hs⟩ := weights_and_sum (by simp [radix]; omega) hhead hR
  refine ⟨hg, ?_⟩
  simp only [radix, List.length_replicate] at hs
  have hh : 1 = ((N : ℝ) - 1) * ((∑ k ∈ range N, R 0 ^ k) * R 0) + R 0 ^ N := by
    nth_rw 1 [hs]
    rw [sum_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [List.getD_replicate _ (mem_range.mp hk), Nat.cast_sub (by omega), Nat.cast_one, pow_succ]
  have hpos : 0 < ∑ k ∈ range N, R 0 ^ k :=
    sum_pos (fun k _ => pow_pos (hR.pos 0) k) (nonempty_range_iff.mpr (by omega))
  apply mul_left_cancel₀ hpos.ne'
  linarith only [hh, geom_sum_mul_neg (R 0) N]

private theorem value (hN : 3 ≤ N) (hR : IsLStarFundamentalSequence (radix N) R)
    (hx : 0 < x 0) (hb : ∀ b, Below N x b) :
    R 0 ≤ zeckendorfRealEval R x ∧ zeckendorfRealEval R x < 1 ∧
      zeckendorfDeltaStar (word N) (radix N) Q R (zeckendorfRealEval R x) =
        zeckendorfRealEval Q x / zeckendorfRealEval R x ^ Real.logb (R 0) (Q 0) := by
  have hm : x ∈ lStarCollection (radix N) := by
    apply mem_lStarCollection_of_forall_tail (fun h => by simp [h] at hx)
    intro b
    obtain ⟨k, hbk, hk, hp⟩ := hb b
    have hle : x b ≤ 1 := by
      rcases hbk.eq_or_lt with rfl | hlt
      · rw [maximal hN le_rfl] at hk; split at hk <;> omega
      · rw [hp b le_rfl hlt, maximal hN le_rfl]; split <;> omega
    refine ⟨b, le_rfl, ?_, fun _ h h' => (h'.not_ge h).elim⟩
    rw [maxLStarBlock_of_le le_rfl, Nat.sub_self, Nat.zero_mod,
      List.getD_replicate _ (by omega)]
    omega
  obtain ⟨hpos, hlt⟩ := hR.bijOn.mapsTo hm
  have hs : Summable (fun k => (x k : ℝ) * R k) := by
    by_contra h
    exact hpos.ne' (tsum_eq_zero_of_not_summable h)
  have hle : R 0 ≤ zeckendorfRealEval R x := by
    refine le_trans ?_ (hs.le_tsum 0 fun j _ => mul_nonneg (Nat.cast_nonneg _) (hR.pos j).le)
    exact le_mul_of_one_le_left (hR.pos 0).le (by exact_mod_cast hx)
  refine ⟨hle, hlt, ?_⟩
  rw [zeckendorfDeltaStar_of_mem_Ico (hR.pos 0) (hR.mem_Ioo 0).2 hle hlt]
  have hex : ∃ y ∈ lStarCollection (radix N), zeckendorfRealEval R y = zeckendorfRealEval R x :=
    ⟨x, hm, rfl⟩
  rw [zeckendorfDeltaStarOne, dite_eq_left hex,
    hR.bijOn.injOn hex.choose_spec.1 hm hex.choose_spec.2,
    zeckendorfRevBar_eq_of_forall_tail hx hb]

private theorem eval_move (hx : x (j + 1) = 1) (hpos : 0 < zeckendorfRealEval Q x)
    (hg : ∀ k, Q k = Q 0 ^ (k + 1)) : zeckendorfRealEval Q (move x j) =
      zeckendorfRealEval Q x + Q 0 ^ (j + 1) * (1 - Q 0) := by
  have hs : Summable (fun k => (x k : ℝ) * Q k) := by
    by_contra h
    exact hpos.ne' (tsum_eq_zero_of_not_summable h)
  have h := (hs.hasSum.add (hasSum_ite_eq j (Q j))).sub (hasSum_ite_eq (j + 1) (Q (j + 1)))
  have he : zeckendorfRealEval Q (move x j) = zeckendorfRealEval Q x + Q j - Q (j + 1) := by
    apply HasSum.tsum_eq
    apply h.congr_fun
    intro k
    by_cases hk : k = j + 1
    · subst k; simp [move, hx]
    by_cases hkj : k = j
    · subst k; simp [move, add_mul]
    simp [unchanged x hkj hk, hkj, hk]
  rw [he, hg j, hg (j + 1), pow_succ _ (j + 1)]
  ring

private theorem exponent_one (hw : 1 / 2 < Q 0) (ht : 0 < R 0) (ht' : R 0 ≤ 1 / 4) :
    zeckendorfGenericExponent Q R = 1 := by
  have hl := Real.log_lt_log ht (show R 0 < Q 0 ^ 2 by nlinarith)
  rw [Real.log_pow] at hl
  have hγ : Real.logb (R 0) (Q 0) < 1 / 2 := by
    rw [Real.logb, div_lt_iff_of_neg (Real.log_neg ht (by linarith))]
    norm_num at hl
    linarith
  have hone : 0 < (1 : ℕ) ∧ Real.logb (R 0) (Q 0) * R 0 ^ (1 - 1 : ℕ) < Q 0 ^ (1 : ℕ) :=
    ⟨by decide, by simpa using hγ.trans hw⟩
  exact le_antisymm (Nat.sInf_le hone) (zeckendorfGenericExponent_spec ⟨1, hone⟩).1

private theorem ratio_lt {x y a d γ : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hs : γ * y * a < x * d) :
    y / x ^ γ < (y + d) / (x + a) ^ γ := by
  have ht := rpow_one_add_le_one_add_mul_self (s := a / x)
    (by linarith [div_pos ha hx]) hγ.le hγ'
  have he : (x + a) ^ γ = x ^ γ * (1 + a / x) ^ γ := by
    rw [← Real.mul_rpow hx.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hx.ne']
  rw [div_lt_div_iff₀ (by positivity) (by positivity), he, mul_left_comm y, mul_comm (y + d)]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left ht hy.le).trans_lt ?_
  rw [mul_add, mul_one, ← mul_assoc, ← mul_div_assoc, add_lt_add_iff_left,
    div_lt_iff₀ hx]
  linarith

-- The two relevant increments, after removing a factor of `t` from the base-N one,
-- are `t^m * t * (1 - t)` and `w^m * w^2 * (1 - w)`, where `m = n - 3`.
private theorem compare {x y w t : ℝ} (m : ℕ) (ht : 0 < t) (ht' : t ≤ 1 / 3)
    (hw : 1 / 2 < w) (hw' : w ≤ 2 / 3) (hx : t ≤ x) (hy : 0 < y)
    (hy' : y + w ^ (m + 2) * (1 - w) < 1) :
    y / x ^ Real.logb t w <
      (y + w ^ (m + 2) * (1 - w)) / (x + t ^ (m + 2) * (1 - t)) ^ Real.logb t w := by
  have hw0 : 0 < w := by linarith
  have ht1 : t < 1 := by linarith
  have hγ := Real.logb_pos_of_base_lt_one ht ht1 hw0 (by linarith)
  have hγ' : Real.logb t w < 7 / 11 := by
    have hp : t ^ 7 < w ^ 11 := calc
      _ ≤ (1 / 3 : ℝ) ^ 7 := pow_le_pow_left₀ ht.le ht' _
      _ < (1 / 2 : ℝ) ^ 11 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hw.le _
    have hl := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    rw [Real.logb, div_lt_iff_of_neg (Real.log_neg ht ht1)]
    linarith
  have hw2 : 1 / 8 ≤ w ^ 2 * (1 - w) := by
    have h : 0 ≤ 1 / 4 + w / 2 - w ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.le) h]
  have ht2 : t * (1 - t) ≤ 2 / 9 := by nlinarith
  rw [pow_add] at hy'
  -- At the first possible shift, use the upper bound on the *new* value; at later
  -- positions, `t / w ≤ 2 / 3` already leaves enough room.
  have hyw : y * t ^ m ≤ 7 / 8 * w ^ m := by
    cases m with
    | zero => simp only [pow_zero, one_mul, mul_one] at hy' ⊢; linarith
    | succ m =>
      have hy1 : y < 1 := by
        linarith [mul_pos (mul_pos (pow_pos hw0 (m + 1)) (pow_pos hw0 2))
          (show 0 < 1 - w by linarith)]
      calc
        _ ≤ t ^ (m + 1) := mul_le_of_le_one_left (by positivity) hy1.le
        _ ≤ w ^ m * (7 / 8 * w) := by
          rw [pow_succ]
          exact mul_le_mul (pow_le_pow_left₀ ht.le (by linarith) m) (by linarith)
            ht.le (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have ha : 0 < t ^ (m + 2) * (1 - t) := mul_pos (by positivity) (sub_pos.mpr ht1)
  apply ratio_lt (ht.trans_le hx) hy ha hγ (by linarith)
  calc
    _ = t * ((Real.logb t w * (y * t ^ m)) * (t * (1 - t))) := by ring
    _ ≤ t * ((7 / 11 * (7 / 8 * w ^ m)) * (2 / 9)) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      exact mul_le_mul (mul_le_mul hγ'.le hyw (by positivity) (by norm_num)) ht2
        (mul_nonneg ht.le (by linarith)) (by positivity)
    _ < t * (w ^ m * (1 / 8)) := by
      apply mul_lt_mul_of_pos_left _ ht
      linarith [pow_pos hw0 m]
    _ ≤ x * (w ^ (m + 2) * (1 - w)) := by
      rw [pow_add, mul_assoc (w ^ m)]
      exact mul_le_mul hx (mul_le_mul_of_nonneg_left hw2 (by positivity))
        (by positivity) (ht.trans_le hx).le

end DeltaStarShift

open DeltaStarShift

/-- **Shifting a unit one entry down increases $\delta^*$ (Lemma 19).** Let $N \ge 3$, let
$L = (1, \dots, 1, 0)$ ($N - 1$ ones followed by $0$, the $N$th order Zeckendorf collection) and
$\tilde L = (N - 1, \dots, N - 1)$ ($N$ entries, the base-$N$ collection), and let $Q$ and
$\tilde Q$ be fundamental sequences of the collections $E^*$ and $\tilde E^*$ of $L$ and
$\tilde L$. Write $\varepsilon_k$ for the $k$th entry of a coefficient function ($k \ge 1$),
$\beta^k$ for the coefficient function with a single $1$ in entry $k$,
$\sum \varepsilon \tilde Q = \sum_k \varepsilon_k \tilde Q_k$, $\delta^*$ for the function
$\delta^*$ of $L$, $\tilde L$, $Q$, $\tilde Q$, and $p$ for the generic exponent of $Q$ and
$\tilde Q$. Then $p = 1$ if $N \ge 4$. Moreover, let $\varepsilon \in E^*$ with
$\varepsilon_1 \ge 1$ and let $n \ge 3$ with $\varepsilon_n = 1$. If some decomposition of
$\varepsilon$ as a sum of disjoint proper $L^*$-blocks has a block whose support interval ends at
entry $n - 1$, then $\varepsilon' = \varepsilon + \beta^{n-1} - \beta^n$ lies in $E^*$ and
$\delta^*(\sum \varepsilon \tilde Q) < \delta^*(\sum \varepsilon' \tilde Q)$.

As printed, $p = 1$ fails for $N = 3$: with $\omega$ and $\tilde\omega$ the first terms of $Q$ and
$\tilde Q$ and $\gamma = \log_{\tilde\omega} \omega$, $\gamma = 0.55467\ldots$ exceeds
$\omega = 0.54368\ldots$, so $p = 2$. The inequality
$\delta^*(\sum \varepsilon \tilde Q) < \delta^*(\sum \varepsilon' \tilde Q)$ fails without
$\varepsilon_1 \ge 1$ (the normalization used where the paper applies it): $\varepsilon = \beta^4$
and $\varepsilon' = \beta^3$ give the value $1$ on both sides.

Source: Sungkon Chang, *Distribution of Zeckendorf Expressions*, INTEGERS 25 (2025), Article A25,
Lemma 19 (`integers-2025-A25-lem-19`). -/
public theorem zeckendorfDeltaStar_lt_shift_baseN {N : ℕ} (hN : 3 ≤ N) {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence (List.replicate (N - 1) 1 ++ [0]) Q)
    (hQ' : IsLStarFundamentalSequence (List.replicate N (N - 1)) Q') :
    (4 ≤ N → zeckendorfGenericExponent Q Q' = 1) ∧
    ∀ ε ∈ lStarCollection (List.replicate (N - 1) 1 ++ [0]), 1 ≤ ε 0 →
      ∀ (n i : ℕ) (I : Set (ℕ × ℕ)), 3 ≤ n → ε (n - 1) = 1 →
        IsLStarBlockSum (List.replicate (N - 1) 1 ++ [0]) I ε → (i, n - 2) ∈ I →
        ε + Pi.single (n - 2) 1 - Pi.single (n - 1) 1 ∈
            lStarCollection (List.replicate (N - 1) 1 ++ [0]) ∧
          zeckendorfDeltaStar (List.replicate (N - 1) 1 ++ [0]) (List.replicate N (N - 1)) Q Q'
              (zeckendorfRealEval Q' ε) <
            zeckendorfDeltaStar (List.replicate (N - 1) 1 ++ [0]) (List.replicate N (N - 1)) Q Q'
              (zeckendorfRealEval Q' (ε + Pi.single (n - 2) 1 - Pi.single (n - 1) 1)) := by
  obtain ⟨hg, hw, hw'⟩ := weights hN hQ
  obtain ⟨hg', ht⟩ := radix_weights hN hQ'
  have ht0 := hQ'.pos 0
  constructor
  · intro h4
    apply exponent_one hw ht0
    nlinarith [show (4 : ℝ) ≤ N by exact_mod_cast h4]
  intro x hx hx0 n i I hn hx1 hI hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change x (m + 1 + 1) = 1 at hx1
  change (i, m + 1) ∈ I at hi
  have hb := below_move hN hI hi hx1
  have hz : 0 < move x (m + 1) 0 := by rw [unchanged x (by omega) (by omega)]; exact hx0
  have hm : move x (m + 1) ∈ lStarCollection (word N) :=
    mem_lStarCollection_of_forall_tail (fun h => hz.ne' (congrFun h 0)) hb
  refine ⟨hm, ?_⟩
  obtain ⟨J, hJ⟩ := hx.2
  obtain ⟨hle, _, hv⟩ := value (Q := Q) hN hQ' hx0 (below_all hN hJ)
  have hv' := (value (Q := Q) hN hQ' hz hb).2.2
  have hy := (hQ.bijOn.mapsTo hx).1
  have hy' := (hQ.bijOn.mapsTo hm).2
  have he := eval_move hx1 hy hg
  rw [he] at hy'
  change zeckendorfDeltaStar (word N) (radix N) Q Q' (zeckendorfRealEval Q' x) <
    zeckendorfDeltaStar (word N) (radix N) Q Q' (zeckendorfRealEval Q' (move x (m + 1)))
  rw [hv, hv', he, eval_move hx1 (ht0.trans_le hle) hg']
  exact DeltaStarShift.compare m ht0 (by nlinarith [show (3 : ℝ) ≤ N by exact_mod_cast hN])
    hw hw' hle hy hy'

end MetaMathlibExt
