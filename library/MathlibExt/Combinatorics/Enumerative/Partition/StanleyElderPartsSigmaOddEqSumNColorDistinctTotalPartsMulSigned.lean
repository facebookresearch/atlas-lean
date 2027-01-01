/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Odd-divisor sum via distinct n-color partitions and signed partition counts

We prove that the sum of the odd divisors is the convolution of the total number of
parts over distinct `n`-color partitions with the signed partition counts. The proof
marks a distinguished colored part, cancels the signed counts over all partitions
against the distinct ones avoiding the marked color, and evaluates the remaining
signed divisor sum using the bijection `d ↦ 2 * d` from divisors with even quotient
to even divisors.

## References

* Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
  INTEGERS 25 (2025), Article A94, Corollary 9.
-/

namespace MetaMathlibExt

open Finset

private def colorsUpTo (m : ℕ) : Finset (ℕ × ℕ) := (nColorPartsUpTo m).toFinset

private theorem mem_colorsUpTo {m : ℕ} {c : ℕ × ℕ} :
    c ∈ colorsUpTo m ↔ 1 ≤ c.2 ∧ c.2 ≤ c.1 ∧ c.1 ≤ m := by
  simp only [colorsUpTo, List.mem_toFinset, mem_nColorPartsUpTo]

private theorem distinctTotal_eq_sum_colors (k m : ℕ) (hkm : k ≤ m) :
    ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card =
      ∑ c ∈ colorsUpTo m,
        (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card := by
  refine (sum_congr rfl fun s hs => ?_).trans
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun s c => c ∈ s)
  obtain ⟨hsmem, hnd⟩ := mem_filter.mp hs
  obtain ⟨hvalid, hsum⟩ := (mem_nColorPartitions k s).mp hsmem
  rw [← Multiset.toFinset_card_of_nodup hnd]
  congr 1
  ext c
  simp only [mem_bipartiteAbove, Multiset.mem_toFinset, mem_colorsUpTo]
  refine (and_iff_right_of_imp fun hc => ⟨(hvalid c hc).1, (hvalid c hc).2, ?_⟩).symm
  exact (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hc)).trans (hsum.le.trans hkm)

private theorem card_mem_distinct_eq_card_not_mem (c : ℕ × ℕ)
    (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1) (k : ℕ) (hk : c.1 ≤ k) :
    (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card =
      (((nColorPartitions (k - c.1)).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card := by
  let insertPart : Multiset (ℕ × ℕ) ↪ Multiset (ℕ × ℕ) :=
    ⟨Multiset.cons c, fun _ _ => (Multiset.cons_inj_right c).mp⟩
  have h : ((nColorPartitions k).filter fun s => s.Nodup).filter (fun s => c ∈ s) =
      (((nColorPartitions (k - c.1)).filter fun s => s.Nodup).filter
        fun s => c ∉ s).map insertPart := by
    ext s
    simp only [mem_filter, mem_nColorPartitions, mem_map, insertPart]
    constructor
    · rintro ⟨⟨⟨hvalid, hsum⟩, hnd⟩, hmem⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons] at hvalid hsum hnd
      exact ⟨t, ⟨⟨⟨hvalid.2, by omega⟩, hnd.2⟩, hnd.1⟩, rfl⟩
    · rintro ⟨t, ⟨⟨⟨hvalid, hsum⟩, hnd⟩, habsent⟩, he⟩
      change c ::ₘ t = s at he
      subst s
      simp only [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Multiset.nodup_cons, Multiset.mem_cons_self, and_true, hsum]
      exact ⟨⟨⟨hc, hvalid⟩, by omega⟩, habsent, hnd⟩
  rw [h, card_map]

private theorem card_mem_distinct_eq_zero (c : ℕ × ℕ) (k : ℕ) (hk : k < c.1) :
    (((nColorPartitions k).filter fun s => s.Nodup).filter fun s => c ∈ s).card = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun s hs hmem => hk.not_ge ?_)
  rw [← ((mem_nColorPartitions k s).mp (mem_filter.mp hs).1).2]
  exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hmem)

private theorem sum_marked_eq_sum_range (c : ℕ × ℕ) (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1)
    (m : ℕ) (hcm : c.1 ≤ m) :
    ∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
        fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) =
      ∑ j ∈ range (m - c.1 + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - c.1 - j), (-1 : ℤ) ^ s.card) := by
  rw [← sum_subset (Icc_subset_Icc_left (hc.1.trans hc.2)) fun k hk hkc => by
      rw [card_mem_distinct_eq_zero c k (by simp only [mem_Icc] at hk hkc; omega),
        Nat.cast_zero, zero_mul],
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.sub_add_comm hcm]
  refine sum_congr rfl fun j _ => ?_
  rw [card_mem_distinct_eq_card_not_mem c hc _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, Nat.sub_sub]

private theorem sum_signed_cancel (c : ℕ × ℕ) (hc : 1 ≤ c.2 ∧ c.2 ≤ c.1)
    (N : ℕ) :
    ∑ j ∈ range (N + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (N - j), (-1 : ℤ) ^ s.card) =
      if c.1 ∣ N then (-1 : ℤ) ^ (N / c.1) else 0 := by
  have hpair : ∑ j ∈ range (N + 1), ((((nColorPartitions j).filter fun s => s.Nodup).filter
        fun s => c ∉ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (N - j), (-1 : ℤ) ^ s.card) =
      ∑ u ∈ nColorPartitions N, ∑ T ∈ (u.toFinset.erase c).powerset,
        (-1 : ℤ) ^ u.card * (-1) ^ T.card := by
    simp only [← nsmul_eq_mul, ← sum_const, sum_sigma']
    refine sum_nbij' (fun a => ⟨a.2.1 + a.2.2, a.2.1.toFinset⟩)
      (fun b => ⟨(b.2.val.map Prod.fst).sum, b.2.val, b.1 - b.2.val⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, t, s⟩ ha
      simp only [mem_sigma, mem_filter, mem_range, mem_nColorPartitions] at ha
      obtain ⟨hj, ⟨⟨⟨htv, hts⟩, -⟩, hct⟩, hsv, hss⟩ := ha
      simp only [mem_sigma, mem_nColorPartitions, mem_powerset, Multiset.map_add,
        Multiset.sum_add, hts, hss]
      refine ⟨⟨fun x hx => (Multiset.mem_add.mp hx).elim (htv x) (hsv x), by omega⟩,
        subset_erase.mpr ⟨Multiset.toFinset_subset.mpr
          (Multiset.subset_of_le (Multiset.le_add_right t s)), ?_⟩⟩
      rwa [Multiset.mem_toFinset]
    · rintro ⟨u, T⟩ hb
      simp only [mem_sigma, mem_nColorPartitions, mem_powerset, subset_erase] at hb
      obtain ⟨⟨huv, hus⟩, hTu, hcT⟩ := hb
      have hTle : T.val ≤ u := Multiset.le_iff_subset T.nodup |>.mpr fun x hx =>
        Multiset.mem_toFinset.mp (hTu hx)
      have hsize := congrArg (fun v => (v.map Prod.fst).sum) (add_tsub_cancel_of_le hTle)
      simp only [Multiset.map_add, Multiset.sum_add, hus] at hsize
      simp only [mem_sigma, mem_filter, mem_range, mem_nColorPartitions]
      exact ⟨by omega, ⟨⟨⟨fun x hx => huv x (Multiset.mem_of_le hTle hx), trivial⟩, T.nodup⟩, hcT⟩,
        fun x hx => huv x (Multiset.mem_of_le tsub_le_self hx), by omega⟩
    · rintro ⟨j, t, s⟩ ha
      simp only [mem_sigma, mem_filter, mem_nColorPartitions] at ha
      simp only [Multiset.toFinset_val, ha.2.1.1.2.dedup, ha.2.1.1.1.2, add_tsub_cancel_left]
    · rintro ⟨u, T⟩ hb
      simp only [mem_sigma, mem_powerset, subset_erase] at hb
      have hTle : T.val ≤ u := Multiset.le_iff_subset T.nodup |>.mpr fun x hx =>
        Multiset.mem_toFinset.mp (hb.2.1 hx)
      simp only [add_tsub_cancel_of_le hTle, val_toFinset]
    · rintro ⟨j, t, s⟩ ha
      simp only [mem_sigma, mem_filter] at ha
      rw [Multiset.toFinset_card_of_nodup ha.2.1.1.2, Multiset.card_add, pow_add,
        mul_right_comm, pow_mul_pow_eq_one _ (by norm_num), one_mul]
  -- Only the partitions of `N` whose parts all equal `c` survive the powerset cancellation.
  have hrep (u : Multiset (ℕ × ℕ)) (hu : u ∈ nColorPartitions N) :
      u.toFinset.erase c = ∅ ↔ c.1 ∣ N ∧ u = Multiset.replicate (N / c.1) c := by
    have hsum := ((mem_nColorPartitions N u).mp hu).2
    rw [erase_eq_empty_iff, ← subset_singleton_iff, subset_singleton_iff']
    simp only [Multiset.mem_toFinset, ← Multiset.eq_replicate_card]
    constructor
    · intro h
      rw [h, Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul] at hsum
      rw [← hsum, Nat.mul_div_cancel _ (hc.1.trans hc.2)]
      exact ⟨dvd_mul_left _ _, h⟩
    · rintro ⟨-, h⟩
      rw [h, Multiset.card_replicate]
  simp only [hpair, ← mul_sum, sum_powerset_neg_one_pow_card, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl fun u hu => if_congr (hrep u hu) rfl rfl]
  by_cases h : c.1 ∣ N
  · have hmem : Multiset.replicate (N / c.1) c ∈ nColorPartitions N :=
      (mem_nColorPartitions _ _).mpr ⟨fun x hx => Multiset.eq_of_mem_replicate hx ▸ hc,
        by simp [Nat.div_mul_cancel h]⟩
    simp [h, hmem]
  · simp [h]

private theorem sum_colorsUpTo_eq (m : ℕ) (F : ℕ → ℤ) :
    ∑ c ∈ colorsUpTo m, F c.1 = ∑ q ∈ Icc 1 m, (q : ℤ) * F q := by
  rw [sum_finset_product _ (Icc 1 m) (Icc 1) fun c => by
    simp only [mem_colorsUpTo, mem_Icc]; omega]
  simp

private theorem ledger_eq (m q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
    (if q ∣ m - q then (-1 : ℤ) ^ ((m - q) / q) else 0) =
      (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hqm
  simp [Nat.add_div_left n hq1, pow_succ]

private theorem sum_ledger_eq_sigmaOdd : ∀ (m : ℕ), 1 ≤ m →
    (∑ q ∈ Icc 1 m, (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0)) =
      (sigmaOdd m : ℤ) := by
  intro m hm
  have hdiv : (Icc 1 m).filter (· ∣ m) = m.divisors := rfl
  -- A divisor contributes its negative exactly when its double is also a divisor.
  have hdouble (d : ℕ) : d ∈ m.divisors.filter (fun q => Even (m / q)) ↔
      2 * d ∈ m.divisors := by
    simp only [mem_filter, Nat.mem_divisors, and_iff_left (Nat.one_le_iff_ne_zero.mp hm),
      even_iff_two_dvd, Nat.mul_comm 2 d]
    rw [and_congr_right fun hd => Nat.dvd_div_iff_mul_dvd hd]
    exact and_iff_right_of_imp dvd_of_mul_right_dvd
  -- Doubling sends the correction terms bijectively to the even divisors.
  have hpair : (∑ d ∈ m.divisors with Even (m / d), (2 : ℤ) * d) =
      ∑ e ∈ m.divisors with Even e, (e : ℤ) := by
    refine sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_
    · exact fun d hd => mem_filter.mpr ⟨(hdouble d).mp hd, even_two_mul d⟩
    · intro e he
      obtain ⟨he, h2⟩ := mem_filter.mp he
      rwa [hdouble, Nat.mul_div_cancel' (even_iff_two_dvd.mp h2)]
    · exact fun d _ => Nat.mul_div_cancel_left d (by decide)
    · exact fun e he => Nat.mul_div_cancel' (even_iff_two_dvd.mp (mem_filter.mp he).2)
    · intro d _
      simp
  have hsplit := sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d : ℤ))
  simp only [Nat.not_odd_iff_even, ← hpair] at hsplit
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, hdiv, sigmaOdd_eq_sum_odd_divisors, Nat.cast_sum,
    eq_sub_of_add_eq hsplit, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : Even (m / d)
  · rw [ite_eq_left h, pow_succ, h.neg_one_pow]
    ring
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).add_one.neg_one_pow, mul_one, sub_zero]

/-- **Odd-divisor sum via distinct $n$-color partitions and signed partition counts.** For
$r \ge 0$ let $C_o(D, r)$ (resp. $C_e(D, r)$) be the total number of parts over the $n$-color
partitions of $r$ into an odd (resp. even) number of distinct colored parts, and let
$C_{e-o}(r) = \sum_\lambda (-1)^{\ell(\lambda)}$, the sum running over all $n$-color partitions
$\lambda$ of $r$, where $\ell(\lambda)$ is the number of parts of $\lambda$ counted with
multiplicity. Then for every $m \ge 1$,
$$\sigma_{\mathrm{odd}}(m) =
\sum_{k=1}^{m} \bigl(C_o(D, k) + C_e(D, k)\bigr)\, C_{e-o}(m-k),$$
where $\sigma_{\mathrm{odd}}(m)$ is the sum of the odd divisors of $m$.

This is the reading given by the paper's derivation from Theorem 8 and Eq. (3). As printed,
with the number $C(D, k)$ of $n$-color partitions of $k$ into distinct colored parts in place
of $C_o(D, k) + C_e(D, k)$, it fails at $m = 3$: $\sigma_{\mathrm{odd}}(3) = 4$, but
$\sum_{k=1}^{3} C(D, k)\, C_{e-o}(3-k) = 1 \cdot (-1) + 2 \cdot (-1) + 5 \cdot 1 = 2$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Corollary 9 (`integers-2025-A94-cor-9`). -/
public theorem sigmaOdd_eq_sum_nColor_distinctTotalParts_mul_signed (m : ℕ) (hm : 1 ≤ m) :
    (sigmaOdd m : ℤ) =
      ∑ k ∈ Finset.Icc 1 m,
        (((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
            ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card : ℕ) : ℤ) *
          ∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card
    := by
  have hmerge : ∀ k : ℕ,
      (∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Odd s.card), s.card) +
        ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup ∧ Even s.card), s.card =
        ∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card := by
    intro k
    have h := Finset.sum_filter_add_sum_filter_not
      ((nColorPartitions k).filter fun s => s.Nodup) (fun s => Odd s.card)
      Multiset.card
    simpa only [Finset.filter_filter, Nat.not_odd_iff_even] using h
  have hA : ∀ k ∈ Icc 1 m,
      ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card : ℕ) : ℤ) =
        ∑ c ∈ colorsUpTo m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) := by
    intro k hk
    have hkm : k ≤ m := (mem_Icc.mp hk).2
    rw [distinctTotal_eq_sum_colors k m hkm, Nat.cast_sum]
  have hC : ∀ c ∈ colorsUpTo m,
      (∑ k ∈ Icc 1 m, ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
        (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card)) =
        (if c.1 ∣ m then (-1 : ℤ) ^ (m / c.1 + 1) else 0) := by
    intro c hc
    obtain ⟨hc1, hc2, hcm⟩ := mem_colorsUpTo.mp hc
    rw [sum_marked_eq_sum_range c ⟨hc1, hc2⟩ m hcm,
      sum_signed_cancel c ⟨hc1, hc2⟩ (m - c.1)]
    exact ledger_eq m c.1 (hc1.trans hc2) hcm
  calc (sigmaOdd m : ℤ)
      = ∑ q ∈ Icc 1 m, (q : ℤ) * (if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0) :=
        (sum_ledger_eq_sigmaOdd m hm).symm
    _ = ∑ c ∈ colorsUpTo m,
        (if c.1 ∣ m then (-1 : ℤ) ^ (m / c.1 + 1) else 0) :=
        (sum_colorsUpTo_eq m
          (fun q => if q ∣ m then (-1 : ℤ) ^ (m / q + 1) else 0)).symm
    _ = ∑ c ∈ colorsUpTo m, ∑ k ∈ Icc 1 m,
        ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
        sum_congr rfl (fun c hc => (hC c hc).symm)
    _ = ∑ k ∈ Icc 1 m, ∑ c ∈ colorsUpTo m,
        ((((nColorPartitions k).filter fun s => s.Nodup).filter
          fun s => c ∈ s).card : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) :=
        sum_comm
    _ = ∑ k ∈ Icc 1 m,
        ((∑ s ∈ (nColorPartitions k).filter (fun s => s.Nodup), s.card : ℕ) : ℤ) *
          (∑ s ∈ nColorPartitions (m - k), (-1 : ℤ) ^ s.card) := by
        refine sum_congr rfl fun k hk => ?_
        rw [hA k hk, Finset.sum_mul]
    _ = _ := by
        refine sum_congr rfl fun k _ => ?_
        rw [hmerge k]

end MetaMathlibExt
