/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum


/-!
# Divisor sums from signed n-color partition parts

Pair an unrestricted partition with one into distinct colored parts. Weighting the first by
its signed number of parts gives the odd-divisor sum; weighting the second instead gives the
full divisor sum. In both cases powerset cancellation leaves only partitions repeating a single
colored part.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 2.
-/

open Finset

namespace MetaMathlibExt

private lemma weighted_powerset (S : Finset (ℕ × ℕ)) (n : ℤ) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (n - U.card) =
      if S = ∅ then n else if S.card = 1 then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ =>
    rw [sum_powerset_insert ha, ← sum_add_distrib]
    calc
      _ = ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card := by
        apply sum_congr rfl
        intro U hU
        have haU : a ∉ U := fun h => ha ((mem_powerset.mp hU) h)
        rw [card_insert_of_notMem haU, pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [sum_powerset_neg_one_pow_card]
        simp [card_insert_of_notMem ha, card_eq_zero]

private lemma sign_parts (S : Finset (Multiset (ℕ × ℕ))) :
    ((∑ s ∈ S.filter (fun s => Odd s.card), s.card : ℕ) : ℤ) -
        ((∑ s ∈ S.filter (fun s => Even s.card), s.card : ℕ) : ℤ) =
      ∑ s ∈ S, (-1 : ℤ) ^ (s.card + 1) * s.card := by
  simp only [Nat.cast_sum, sum_filter, Nat.cast_ite, Nat.cast_zero, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases Nat.even_or_odd s.card with h | h
  · simp [h, Nat.not_odd_iff_even.mpr h, pow_succ, h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h, pow_succ, h.neg_one_pow]

private lemma split_sign (s t : Multiset (ℕ × ℕ)) :
    (-1 : ℤ) ^ (s.card + 1) * s.card =
      (-1 : ℤ) ^ ((s + t).card + 1) *
        ((-1 : ℤ) ^ t.card * ((s + t).card - (t.card : ℤ))) := by
  rw [Multiset.card_add, Nat.cast_add]
  have h : (-1 : ℤ) ^ (t.card + t.card) = 1 := by
    have heven : Even (t.card + t.card) := ⟨t.card, rfl⟩
    exact heven.neg_one_pow
  calc
    _ = (-1 : ℤ) ^ (s.card + 1) * (-1 : ℤ) ^ (t.card + t.card) * s.card := by rw [h]; ring
    _ = _ := by rw [← pow_add]; ring_nf

-- A pair is equivalent to its union together with the subset of colors taken by the
-- distinct partition. The weight can depend on both the total length and the subset size.
private lemma split_convolution (m : ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ k ∈ range (m + 1), ∑ s ∈ nColorPartitions k,
        ∑ t ∈ (nColorPartitions (m - k)).filter Multiset.Nodup, F (s + t).card t.card) =
      ∑ s ∈ nColorPartitions m, ∑ U ∈ s.toFinset.powerset, F s.card U.card := by
  let A := (range (m + 1)).sigma fun k =>
    nColorPartitions k ×ˢ ((nColorPartitions (m - k)).filter Multiset.Nodup)
  let B := (nColorPartitions m).sigma fun s => s.toFinset.powerset
  have hsum :
      (∑ a ∈ A, F (a.2.1 + a.2.2).card a.2.2.card) =
        ∑ b ∈ B, F b.1.card b.2.card := by
    refine sum_nbij' (fun a => ⟨a.2.1 + a.2.2, a.2.2.toFinset⟩)
      (fun b => ⟨((b.1 - b.2.val).map Prod.fst).sum, b.1 - b.2.val, b.2.val⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, s, t⟩ ha
      obtain ⟨hk, hst⟩ := mem_sigma.mp ha
      obtain ⟨hs, ht⟩ := mem_product.mp hst
      obtain ⟨ht, hnd⟩ := mem_filter.mp ht
      obtain ⟨hsv, hss⟩ := (mem_nColorPartitions k s).mp hs
      obtain ⟨htv, hts⟩ := (mem_nColorPartitions (m - k) t).mp ht
      apply mem_sigma.mpr
      refine ⟨(mem_nColorPartitions m (s + t)).mpr ⟨?_, ?_⟩, mem_powerset.mpr ?_⟩
      · intro a ha
        rcases Multiset.mem_add.mp ha with ha | ha
        · exact hsv a ha
        · exact htv a ha
      · simp [Multiset.map_add, hss, hts, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
      · intro a ha
        exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_toFinset.mp ha)))
    · rintro ⟨s, U⟩ hb
      obtain ⟨hs, hU⟩ := mem_sigma.mp hb
      have hle : U.val ≤ s := (Multiset.le_iff_subset U.nodup).mpr
        (fun a ha => Multiset.mem_toFinset.mp ((mem_powerset.mp hU) ha))
      obtain ⟨hsv, hss⟩ := (mem_nColorPartitions m s).mp hs
      have heq : s - U.val + U.val = s := Multiset.sub_add_cancel hle
      have hw : ((s - U.val).map Prod.fst).sum + (U.val.map Prod.fst).sum = m := by
        rw [← Multiset.sum_add, ← Multiset.map_add, heq, hss]
      apply mem_sigma.mpr
      dsimp only
      refine ⟨mem_range.mpr (by omega), mem_product.mpr ⟨?_, mem_filter.mpr ⟨?_, U.nodup⟩⟩⟩
      · exact (mem_nColorPartitions _ _).mpr
          ⟨fun a ha => hsv a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha), rfl⟩
      · exact (mem_nColorPartitions _ _).mpr
          ⟨fun a ha => hsv a (Multiset.mem_of_le hle ha), by dsimp only; omega⟩
    · rintro ⟨k, s, t⟩ ha
      obtain ⟨hs, ht⟩ := mem_product.mp (mem_sigma.mp ha).2
      obtain ⟨ht, hnd⟩ := mem_filter.mp ht
      have hss := ((mem_nColorPartitions k s).mp hs).2
      simp [Multiset.toFinset_val, hnd.dedup, hss]
    · rintro ⟨s, U⟩ hb
      have hle : U.val ≤ s := (Multiset.le_iff_subset U.nodup).mpr
        (fun a ha => Multiset.mem_toFinset.mp ((mem_powerset.mp (mem_sigma.mp hb).2) ha))
      simp [Multiset.sub_add_cancel hle]
    · rintro ⟨k, s, t⟩ ha
      have hnd := (mem_filter.mp (mem_product.mp (mem_sigma.mp ha).2).2).2
      simp only [Multiset.toFinset_card_of_nodup hnd]
  simpa only [A, B, sum_sigma, sum_product] using hsum

-- For a nonempty support the constant term `c` cancels. A singleton support leaves
-- weight `w` evaluated at the multiplicity of its unique colored part.
private lemma surviving_partitions (m : ℕ) (hm : 1 ≤ m) (w c : ℕ → ℤ) :
    (∑ k ∈ range (m + 1), ∑ s ∈ nColorPartitions k,
        ∑ t ∈ (nColorPartitions (m - k)).filter Multiset.Nodup,
          w (s + t).card * ((-1 : ℤ) ^ t.card * (c (s + t).card - t.card))) =
      ∑ d ∈ m.divisors, w (m / d) * d := by
  rw [split_convolution m (fun r j => w r * ((-1 : ℤ) ^ j * (c r - j)))]
  have hcollapse :
      (∑ s ∈ nColorPartitions m, ∑ U ∈ s.toFinset.powerset,
        w s.card * ((-1 : ℤ) ^ U.card * (c s.card - U.card))) =
      ∑ s ∈ (nColorPartitions m).filter (fun s => s.toFinset.card = 1), w s.card := by
    rw [sum_filter]
    apply sum_congr rfl
    intro s hs
    have hne : s.toFinset ≠ ∅ := by
      intro h
      have hz : s = 0 := Multiset.toFinset_eq_empty.mp h
      have hw := ((mem_nColorPartitions m s).mp hs).2
      simp [hz] at hw
      omega
    rw [← mul_sum, weighted_powerset, ite_eq_right hne]
    split_ifs <;> simp
  rw [hcollapse]
  have hsum :
      (∑ a ∈ m.divisors.sigma (Icc 1), w (m / a.1)) =
      ∑ s ∈ (nColorPartitions m).filter (fun s => s.toFinset.card = 1), w s.card := by
    refine sum_bij (fun a _ => Multiset.replicate (m / a.1) (a.1, a.2)) ?_ ?_ ?_ ?_
    · rintro ⟨d, j⟩ ha
      obtain ⟨hd, hj⟩ := mem_sigma.mp ha
      have hq : 0 < m / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
      apply mem_filter.mpr
      refine ⟨(mem_nColorPartitions m _).mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        have hx' := Multiset.eq_of_mem_replicate hx
        simpa only [hx'] using mem_Icc.mp hj
      · simp [Multiset.map_replicate, Multiset.sum_replicate,
          Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
      · simp [Multiset.toFinset_replicate, hq.ne']
    · rintro ⟨d, j⟩ ha ⟨e, l⟩ hb heq
      have hd := (mem_sigma.mp ha).1
      have he := (mem_sigma.mp hb).1
      have hq : m / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
      have hr : m / e ≠ 0 := (Nat.div_pos (Nat.divisor_le he) (Nat.pos_of_mem_divisors he)).ne'
      have h := congrArg Multiset.toFinset heq
      simp only [Multiset.toFinset_replicate, hq, hr, ite_false, singleton_inj] at h
      cases h
      rfl
    · intro s hs
      obtain ⟨hs, hcard⟩ := mem_filter.mp hs
      obtain ⟨a, ha⟩ := card_eq_one.mp hcard
      have ham : a ∈ s := Multiset.mem_toFinset.mp (by rw [ha]; exact mem_singleton_self _)
      have hr : s = Multiset.replicate s.card a := Multiset.eq_replicate_card.mpr (by
        intro b hb
        have hb' := Multiset.mem_toFinset.mpr hb
        rw [ha] at hb'
        exact mem_singleton.mp hb')
      obtain ⟨hv, hw⟩ := (mem_nColorPartitions m s).mp hs
      have hva := hv a ham
      have hdpos : 0 < a.1 := hva.1.trans hva.2
      have hweight : s.card * a.1 = m := by
        have h := congrArg (fun t => (t.map Prod.fst).sum) hr
        simpa only [hw, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
          using h.symm
      have hd : a.1 ∈ m.divisors := Nat.mem_divisors.mpr
        ⟨⟨s.card, by rw [← hweight, Nat.mul_comm]⟩, by omega⟩
      have hq : m / a.1 = s.card := by rw [← hweight, Nat.mul_div_cancel _ hdpos]
      refine ⟨⟨a.1, a.2⟩, mem_sigma.mpr ⟨hd, mem_Icc.mpr hva⟩, ?_⟩
      simpa only [hq, Prod.mk.eta] using hr.symm
    · intro a ha
      simp
  simpa [sum_sigma, Nat.card_Icc, Nat.add_sub_cancel, mul_comm] using hsum.symm

private lemma alternating_divisors (m : ℕ) (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (-1 : ℤ) ^ (m / d + 1) * d) = sigmaOdd m := by
  have hpair :
      (∑ d ∈ m.divisors.filter (fun d => Even (m / d)), (2 : ℤ) * d) =
      ∑ e ∈ m.divisors.filter Even, (e : ℤ) := by
    refine sum_nbij' (fun d => 2 * d) (fun e => e / 2) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd, hq⟩ := mem_filter.mp hd
      obtain ⟨q, hq⟩ := hq
      have hw := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      have heq : m = (2 * d) * q := by rw [← hw, hq]; ring
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q, heq⟩, by omega⟩, even_two_mul d⟩
    · intro e he
      obtain ⟨he, hev⟩ := mem_filter.mp he
      have hepos := Nat.pos_of_mem_divisors he
      have hdpos : 0 < e / 2 := by obtain ⟨q, hq⟩ := hev; omega
      have heq : e = e / 2 * 2 := by obtain ⟨q, hq⟩ := hev; omega
      obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors he
      have hmq : m = (e / 2) * (2 * q) := by
        calc
          m = e * q := hq
          _ = _ := by
            conv_lhs => rw [heq]
            ac_rfl
      have hmquot : m / (e / 2) = 2 * q := by
        rw [hmq, Nat.mul_div_cancel_left _ hdpos]
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, ?_⟩
      · exact ⟨2 * q, hmq⟩
      · rw [hmquot]
        exact even_two_mul q
    · intro d hd
      simp
    · intro e he
      obtain ⟨he, ⟨q, hq⟩⟩ := mem_filter.mp he
      omega
    · intro d hd
      simp
  have hsplit :
      (sigmaOdd m : ℤ) + (∑ d ∈ m.divisors.filter Even, (d : ℤ)) =
      ∑ d ∈ m.divisors, (d : ℤ) := by
    simp only [sigmaOdd, Nat.cast_sum, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    rcases Nat.even_or_odd d with h | h
    · simp [h, Nat.not_odd_iff_even.mpr h]
    · simp [h, Nat.not_even_iff_odd.mpr h]
  calc
    _ = (∑ d ∈ m.divisors, (d : ℤ)) -
        (∑ d ∈ m.divisors.filter (fun d => Even (m / d)), (2 : ℤ) * d) := by
      rw [sum_filter, ← sum_sub_distrib]
      apply sum_congr rfl
      intro d hd
      rcases Nat.even_or_odd (m / d) with h | h
      · simp [h, pow_succ, h.neg_one_pow]; ring
      · simp [Nat.not_even_iff_odd.mpr h, pow_succ, h.neg_one_pow]
    _ = _ := by rw [hpair, ← hsplit]; ring

/-- **Odd-divisor sum via the total number of parts of $n$-color partitions.** For $r \ge 0$
let $T_o(r)$ (resp. $T_e(r)$) be the total number of parts, counted with multiplicity, over the
$n$-color partitions of $r$ having an odd (resp. even) number of parts, and let $C(D, r)$ be the
number of $n$-color partitions of $r$ into distinct colored parts. Then for every $m \ge 1$,
$$\sigma_{\mathrm{odd}}(m) = \sum_{k=1}^{m} \bigl(T_o(k) - T_e(k)\bigr)\, C(D, m-k),$$
where $\sigma_{\mathrm{odd}}(m)$ is the sum of the odd divisors of $m$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 2 (`integers-2025-A94-cor-2`). -/
public theorem sigmaOdd_eq_sum_nColor_partsDiff_mul_distinct (m : ℕ) (hm : 1 ≤ m) :
    (sigmaOdd m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => Odd s.card), s.card : ℕ) : ℤ) -
            ((∑ s ∈ (nColorPartitions k).filter (fun s => Even s.card), s.card : ℕ) : ℤ)) *
          ((nColorPartitions (m - k)).filter fun s => s.Nodup).card := by
  have h := (surviving_partitions m hm (fun r => (-1) ^ (r + 1)) Nat.cast).trans
    (alternating_divisors m hm)
  simp only [← split_sign, sum_const, nsmul_eq_mul, ← mul_sum] at h
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_succ_left_eq_Icc (Nat.zero_le m),
    sum_insert (by simp)] at h
  have hzero : (∑ s ∈ nColorPartitions 0, (-1 : ℤ) ^ (s.card + 1) * s.card) = 0 := by
    simp [nColorPartitions, nColorPartsUpTo, multisetsWithSizeSum]
  rw [hzero, mul_zero, zero_add] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm, sign_parts]

/-- **Divisor sum via distinct $n$-color partitions.** For $r \ge 0$ let $C(r)$ be the number
of $n$-color partitions of $r$, and let $C_o(D, r)$ (resp. $C_e(D, r)$) be the total number of
parts over the $n$-color partitions of $r$ into an odd (resp. even) number of distinct colored
parts. Then for every $m \ge 1$,
$$\sigma(m) = \sum_{k=1}^{m} \bigl(C_o(D, k) - C_e(D, k)\bigr)\, C(m-k),$$
where $\sigma(m)$ is the sum of the divisors of $m$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 8 (`integers-2025-A94-cor-8`). -/
public theorem sigma_eq_sum_nColor_distinctPartsDiff (m : ℕ) (hm : 1 ≤ m) :
    (ArithmeticFunction.sigma 1 m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card : ℕ) : ℤ) -
            ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) :
              ℤ)) *
          (nColorPartitions (m - k)).card := by
  -- With zero constant term the sign and the length both come from the distinct partition.
  have h := surviving_partitions m hm (fun _ => 1) (fun _ => 0)
  simp only [one_mul, zero_sub, mul_neg, sum_const, nsmul_eq_mul] at h
  rw [← sum_range_reflect, Nat.add_sub_cancel, Nat.range_succ_eq_Icc_zero,
    ← insert_Icc_succ_left_eq_Icc (Nat.zero_le m), sum_insert (by simp)] at h
  have hzero : (∑ t ∈ (nColorPartitions 0).filter Multiset.Nodup,
      -((-1 : ℤ) ^ t.card * t.card)) = 0 := by
    simp [sum_filter, nColorPartitions, nColorPartsUpTo, multisetsWithSizeSum]
  rw [Nat.sub_zero, Nat.sub_self, hzero, mul_zero, zero_add] at h
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← h]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.sub_sub_self (mem_Icc.mp hk).2, mul_comm, ← filter_filter, ← filter_filter, sign_parts]
  simp only [pow_succ, mul_neg_one, neg_mul]

end MetaMathlibExt
