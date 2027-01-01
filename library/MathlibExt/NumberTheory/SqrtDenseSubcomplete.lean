/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCyclic

/-!
# Square-root dense sets are subcomplete (Erdős Problem 344)

`MathlibExt.NumberTheory.SqrtDenseSubcomplete` proves `sqrtDenseSubcomplete_holds` with
`C = 1024`: if a set contains at least `1024 √n` positive integers up to `n` for all large
`n`, its finite subset sums contain an infinite arithmetic progression.

We use the partition into alternate terms from Szemerédi and Vu. On one side we need
arbitrarily long progressions of a *fixed* step; on the other, bounded gaps between
subset sums even after deleting an initial segment.

For the first side we use a different finite argument. Pair nearby terms and work with the
multiset of their differences. A recursive pairing within eight bins makes the differences
smaller still. Use the smaller differences to find a progression, and groups of the larger
differences summing to zero modulo its step to extend it. This gives enough length to combine
successive blocks without increasing the step. On the second side a finite reserve of terms
lets us correct residues by taking complements.

## References

* [E. Szemerédi and V. Vu, *Long arithmetic progressions in sumsets: thresholds and bounds*
  (§§6.4, 6.9 and 9, in particular Lemma 6.5 and Theorem 9.4)][szemerediVu2005long].
-/

namespace MathlibExt.NumberTheory.SqrtDenseSubcompleteErdosProblem344Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #344, https://www.erdosproblems.com/344 (status
PROVED); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980), p. 54. UnsolvedMath record UM-30006831 (`EP-344`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`≫ N^{1/2}` is read as `≥ C N^{1/2}` for a suitable absolute constant `C` and all large `N`
(Folkman's conjecture as stated by Szemerédi and Vu; erdosproblems.com's definitions page: `≫` hides
an absolute constant, and dependence on a parameter would be shown by a subscript): with an
arbitrary constant the claim fails, by the example after Conjecture 1.3 of their Annals paper (the
union of the intervals `[m^{2i}/4, m^{2i}/2]` has density `Ω(n^{1/2})` and is not subcomplete;
erdosproblems.com/344 likewise records that the constant `√2` would be best possible), and `C
N^{1/2} ≤ |A ∩ [1, 1]|` is impossible for `C > 1`. Compared with the formal-conjectures statement
`ErdosProblems/344.lean` (identical reading; no code imported).
-/

open Filter

@[expose] public section

/-- `P(A)`: the sums of the finite subsets of `A`. -/
def subsetSums (A : Set ℕ) : Set ℕ :=
  {s | ∃ T : Finset ℕ, (T : Set ℕ) ⊆ A ∧ s = ∑ n ∈ T, n}

/-- Erdős Problem 344 (Folkman's conjecture), with `|A ∩ {1, …, N}| ≫ N^{1/2}` read as
`≥ C N^{1/2}` for a suitable absolute constant `C`: such a set `A` is subcomplete, i.e. `P(A)`
contains an infinite arithmetic progression. -/
def sqrtDenseSubcomplete : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℕ, (∀ᶠ N : ℕ in atTop, C * Real.sqrt N ≤ (A ∩ Set.Icc 1 N).ncard) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, a + i * d ∈ subsetSums A

end

section Finite

open Multiset

/-- A progression with `l` steps of size `d` in the sums of submultisets of `s`. -/
private def Runs (s : Multiset ℕ) (d l : ℕ) : Prop :=
  ∃ a : ℕ, ∀ i ≤ l, ∃ t ≤ s, t.sum = a + i * d

/-- Choose one term from a pair, according as its difference was used or not. -/
private lemma lift_pair {x y : ℕ} (hxy : x < y) {s t : Multiset ℕ}
    (lift : ∃ b : ℕ, ∀ u ≤ t, ∃ v ≤ s, v.sum = b + u.sum) :
    ∃ b : ℕ, ∀ u ≤ (y - x) ::ₘ t, ∃ v ≤ x ::ₘ y ::ₘ s, v.sum = b + u.sum := by
  obtain ⟨b, hb⟩ := lift
  refine ⟨x + b, fun u hu => ?_⟩
  by_cases h : y - x ∈ u
  · obtain ⟨w, rfl⟩ := exists_cons_of_mem h
    obtain ⟨v, hv, he⟩ := hb w ((cons_le_cons_iff _).mp hu)
    refine ⟨y ::ₘ v, (cons_le_cons y hv).trans (le_cons_self _ _), ?_⟩
    rw [sum_cons, sum_cons, he]
    omega
  · obtain ⟨v, hv, he⟩ := hb u ((le_cons_of_notMem h).mp hu)
    refine ⟨x ::ₘ v, cons_le_cons x (hv.trans (le_cons_self _ _)), ?_⟩
    rw [sum_cons, he, add_assoc]

/-- For `b` bins of width `w + 1`, multiplicities at most `c` and at least `b * c + 2 * k`
terms, construct `k` positive differences at most `w` by pairing within bins. Each difference
is bounded by an original term, and a single translate sends all sums of submultisets of the
differences to sums of submultisets of the original terms. -/
private lemma pair_bins (w b c k : ℕ) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, x < b * (w + 1)) (hc : ∀ x, count x s ≤ c)
    (hk : b * c + 2 * k ≤ s.card) :
    ∃ t : Multiset ℕ, t.card = k ∧ (∀ x ∈ t, 0 < x ∧ x ≤ w) ∧
      (∀ x ∈ t, ∃ y ∈ s, x ≤ y) ∧ ∃ a : ℕ, ∀ u ≤ t, ∃ v ≤ s, v.sum = a + u.sum := by
  induction k generalizing s with
  | zero =>
    exact ⟨0, rfl, by simp, by simp, 0, fun u hu => ⟨u, hu.trans (zero_le _), by simp⟩⟩
  | succ k ih =>
    have hsize : (Finset.range b).card < s.toFinset.card := by
      rw [Finset.card_range]
      by_contra! h
      have h₁ := Finset.sum_le_card_nsmul s.toFinset (fun x => count x s) c
        (fun x _ => hc x)
      rw [toFinset_sum_count_eq, smul_eq_mul] at h₁
      have := h₁.trans (Nat.mul_le_mul_right c h)
      omega
    obtain ⟨x, hx, y, hy, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (f := fun x => x / (w + 1)) hsize (fun z hz => Finset.mem_range.mpr
        ((Nat.div_lt_iff_lt_mul (by omega)).mpr (hs z (mem_toFinset.mp hz))))
    have hp : ∃ x ∈ s, ∃ y ∈ s, x < y ∧ y - x ≤ w := by
      have hx' := Nat.mod_add_div x (w + 1)
      have hy' := Nat.mod_add_div y (w + 1)
      have hmx := Nat.mod_lt x (show 0 < w + 1 by omega)
      have hmy := Nat.mod_lt y (show 0 < w + 1 by omega)
      rw [he] at hx'
      rcases hne.lt_or_gt with h | h
      · exact ⟨x, mem_toFinset.mp hx, y, mem_toFinset.mp hy, h, by omega⟩
      · exact ⟨y, mem_toFinset.mp hy, x, mem_toFinset.mp hx, h, by omega⟩
    obtain ⟨p, hp, q, hq, hpq, hw⟩ := hp
    obtain ⟨s', rfl⟩ := exists_cons_of_mem hp
    obtain ⟨r, rfl⟩ := exists_cons_of_mem ((mem_cons.mp hq).resolve_left hpq.ne')
    have hr : r ≤ p ::ₘ q ::ₘ r := (le_cons_self _ _).trans (le_cons_self _ _)
    obtain ⟨t, ht, htw, htq, hl⟩ := ih r (fun z hz => hs z (mem_of_le hr hz))
      (fun z => (count_le_of_le z hr).trans (hc z)) (by simp only [card_cons] at hk; omega)
    refine ⟨(q - p) ::ₘ t, by rw [card_cons, ht], ?_, ?_, lift_pair hpq hl⟩
    · intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · exact ⟨by omega, hw⟩
      · exact htw z hz
    · intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · exact ⟨q, by simp, Nat.sub_le _ _⟩
      obtain ⟨y, hy, hzy⟩ := htq z hz
      exact ⟨y, mem_of_le hr hy, hzy⟩

/-- Split the multiset after the `k` smallest entries. -/
private lemma split_smallest (s : Multiset ℕ) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t u : Multiset ℕ, s = t + u ∧ t.card = k ∧ ∀ x ∈ t, ∀ y ∈ u, x ≤ y := by
  let l := s.sort (· ≤ ·)
  refine ⟨l.take k, l.drop k, ?_, ?_, ?_⟩
  · rw [coe_add, List.take_append_drop, sort_eq]
  · rw [coe_card, List.length_take, length_sort, min_eq_left hk]
  · have h : (l.take k ++ l.drop k).Pairwise (· ≤ ·) := by
      rw [List.take_append_drop]
      exact pairwise_sort s _
    exact fun x hx y hy => (List.pairwise_append.mp h).2.2 x (mem_coe.mp hx) y (mem_coe.mp hy)

/-- Use the cyclic zero-sum theorem on any `d` entries, retaining multiplicities. -/
private lemma divisible_chunk (s : Multiset ℕ) {d : ℕ} (hd : 0 < d) (hs : d ≤ s.card) :
    ∃ t ≤ s, 0 < t.card ∧ t.card ≤ d ∧ d ∣ t.sum := by
  let l := s.toList.take d
  have hl : l.length = d := by simp [l, min_eq_left hs]
  let f : Fin d → ℕ := fun i => l.get (Fin.cast hl.symm i)
  have hf : (∑ i, ({f i} : Multiset ℕ)) ≤ s := by
    have he : (∑ i, ({f i} : Multiset ℕ)) = (l : Multiset ℕ) := by
      rw [← List.sum_ofFn, show (fun i => ({f i} : Multiset ℕ)) =
        (fun x : ℕ => ({x} : Multiset ℕ)) ∘ f by rfl, ← List.map_ofFn]
      have hfl : List.ofFn f = l := (List.ofFn_congr hl l.get).symm.trans (List.ofFn_get _)
      rw [hfl, ← sum_coe, ← map_coe, sum_map_singleton]
    rw [he]
    exact (coe_le.mpr (List.take_sublist d s.toList).subperm).trans_eq (coe_toList s)
  obtain ⟨I, hI, hz, _⟩ := MetaMathlibExt.ZMod.exists_zero_sum_cross_number_le_one hd
    (fun i => (f i : ZMod d))
  refine ⟨∑ i ∈ I, ({f i} : Multiset ℕ),
    (Finset.sum_le_sum_of_subset (Finset.subset_univ I)).trans hf, ?_⟩
  have hcard : (∑ i ∈ I, ({f i} : Multiset ℕ)).card = I.card := by simp
  rw [hcard]
  refine ⟨Finset.card_pos.mpr hI, by simpa using Finset.card_le_univ I, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Multiset.sum_sum]
  simpa using hz

/-- Each divisible chunk extends the progression by at least its cardinality and at most
`l` steps. Thus there is no gap between consecutive translates. -/
private lemma extend_run {s : Multiset ℕ} {d l : ℕ} (hd : 0 < d) (hdl : d ≤ l)
    (h : Runs s d l) (t : Multiset ℕ) (ht : ∀ x ∈ t, d ≤ x ∧ x ≤ l) :
    Runs (s + t) d t.card := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun i => ?_⟩
  induction i using Nat.strong_induction_on generalizing t with
  | ind i ih =>
    intro hi
    by_cases hil : i ≤ l
    · obtain ⟨u, hu, he⟩ := ha i hil
      exact ⟨u, hu.trans (le_add_right _ _), he⟩
    obtain ⟨u, hu, hpos, hsize, k, hk⟩ := divisible_chunk t hd (by omega)
    have hlo := card_nsmul_le_sum (s := u) (a := d) (fun x hx => (ht x (mem_of_le hu hx)).1)
    have hhi := sum_le_card_nsmul u l (fun x hx => (ht x (mem_of_le hu hx)).2)
    rw [smul_eq_mul, hk, mul_comm] at hlo
    rw [smul_eq_mul, hk] at hhi
    have hul := Nat.le_of_mul_le_mul_left hlo hd
    have hkl := Nat.le_of_mul_le_mul_left (hhi.trans (Nat.mul_le_mul_right l hsize)) hd
    obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp hu
    rw [card_add] at hi
    obtain ⟨v, hv, he⟩ := ih (i - k) (by omega) r
      (fun x hx => ht x (mem_add.mpr (.inr hx))) (by omega)
    refine ⟨v + u, ?_, ?_⟩
    · rw [add_comm u, ← add_assoc]
      exact add_le_add_left hv _
    · rw [sum_add, he, hk, mul_comm d, add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]

/-- A linear number of terms in `[1,n]`, with repetition allowed, suffices for `n` steps.
The step is at most some term of the multiset, even if `n` is a loose upper bound. -/
private lemma run_of_many (n : ℕ) (hn : 0 < n) (s : Multiset ℕ)
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ n) (hc : 32 * n ≤ s.card) :
    ∃ d : ℕ, 0 < d ∧ (∃ x ∈ s, d ≤ x) ∧ Runs s d n := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases h : ∃ x, n ≤ count x s
    · obtain ⟨x, hx⟩ := h
      have hm := count_pos.mp (hn.trans_le hx)
      refine ⟨x, (hs x hm).1, ⟨x, hm, le_rfl⟩, 0, fun i hi => ?_⟩
      exact ⟨replicate i x, le_count_iff_replicate_le.mp (hi.trans hx), by simp⟩
    push Not at h
    let w := n / 8
    obtain ⟨t, htc, ht, htq, a, ha⟩ := pair_bins w 8 n (32 * w + n) s
      (fun x hx => (hs x hx).2.trans_lt (by omega)) (fun x => (h x).le) (by omega)
    have hw : 0 < w := by
      obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.mp (show 0 < t.card by omega)
      exact (ht x hx).1.trans_le (ht x hx).2
    obtain ⟨u, v, rfl, hu, huv⟩ := split_smallest t (32 * w) (by omega)
    obtain ⟨d, hd, ⟨x, hx, hdx⟩, hrun⟩ := ih w (by omega) hw u
      (fun z hz => ht z (mem_add.mpr (.inl hz))) hu.ge
    have hdw := hdx.trans (ht x (mem_add.mpr (.inl hx))).2
    obtain ⟨b, hb⟩ := extend_run hd hdw hrun v (fun y hy =>
      ⟨hdx.trans (huv x hx y hy), (ht y (mem_add.mpr (.inr hy))).2⟩)
    rw [card_add, hu, Nat.add_left_cancel_iff] at htc
    have ht' : Runs s d n := by
      refine ⟨a + b, fun i hi => ?_⟩
      obtain ⟨r, hr, he⟩ := hb i (hi.trans htc.ge)
      obtain ⟨q, hq, heq⟩ := ha r hr
      exact ⟨q, hq, by rw [heq, he, add_assoc]⟩
    obtain ⟨p, hp, hxp⟩ := htq x (mem_add.mpr (.inl hx))
    exact ⟨d, hd, ⟨p, hp, hdx.trans hxp⟩, ht'⟩

/-- For distinct entries below the quadratic bound we only need a linear number of steps,
not a quadratic one. We also control the step, to allow the next block to be joined. -/
private lemma block_run {n : ℕ} (hn : 0 < n) (s : Finset ℕ) (hc : 129 * n ≤ s.card)
    (hs : ∀ x ∈ s, x ≤ n ^ 2) : ∃ d ∈ Finset.Icc 1 n, Runs s.val d (2 * n) := by
  obtain ⟨t, htc, ht, _, a, ha⟩ := pair_bins n n 1 (32 * (2 * n)) s.val
    (fun x hx => (hs x hx).trans_lt (by rw [sq, Nat.mul_succ]; omega))
    (nodup_iff_count_le_one.mp s.nodup) (by rw [Finset.card_val]; omega)
  obtain ⟨d, hd, ⟨x, hx, hdx⟩, b, hb⟩ := run_of_many (2 * n) (by omega) t
    (fun y hy => ⟨(ht y hy).1, (ht y hy).2.trans (by omega)⟩) htc.ge
  refine ⟨d, Finset.mem_Icc.mpr ⟨hd, hdx.trans (ht x hx).2⟩, a + b, fun i hi => ?_⟩
  obtain ⟨u, hu, he⟩ := hb i hi
  obtain ⟨v, hv, hv'⟩ := ha u hu
  exact ⟨v, hv, by rw [hv', he, add_assoc]⟩

/-- If the new step is smaller, keep just the new progression. Otherwise use the old
progression for the remainder on division by the new step. -/
private lemma join_runs {s t : Multiset ℕ} {d e n : ℕ} (he : 0 < e) (hen : e ≤ n)
    (hs : Runs s d n) (ht : Runs t e (2 * n)) : Runs (s + t) (min d e) (2 * n) := by
  obtain ⟨b, hb⟩ := ht
  rcases le_total e d with h | h
  · rw [min_eq_right h]
    refine ⟨b, fun i hi => ?_⟩
    obtain ⟨v, hv, heq⟩ := hb i hi
    exact ⟨v, hv.trans (le_add_left _ _), heq⟩
  rw [min_eq_left h]
  obtain ⟨a, ha⟩ := hs
  refine ⟨a + b, fun i hi => ?_⟩
  obtain ⟨u, hu, heu⟩ := ha (i % e) ((Nat.mod_lt i he).le.trans hen)
  obtain ⟨v, hv, hev⟩ := hb (i / e * d)
    ((Nat.mul_le_mul_left _ h).trans ((Nat.div_mul_le_self i e).trans hi))
  refine ⟨u + v, add_le_add hu hv, ?_⟩
  rw [sum_add, heu, hev, mul_right_comm (i / e), add_add_add_comm, ← Nat.add_mul,
    mul_comm (i / e), Nat.mod_add_div]

end Finite

open Finset

/-- Successive blocks of a rapidly counted sequence supply unboundedly many lengths for a
single common step, by pigeonholing the steps below the first scale `N`. -/
private lemma fixed_step {f : ℕ → ℕ} (hf : StrictMono f) {N : ℕ} (hN : 0 < N)
    (hbound : ∀ n ≥ N, ∀ i < 512 * n, f i ≤ n ^ 2) :
    ∃ d : ℕ, 0 < d ∧ ∀ l : ℕ, ∃ a : ℕ, ∀ i ≤ l, a + i * d ∈ subsetSums (Set.range f) := by
  let S := fun p q : ℕ => (Ico p q).image f
  have block (n p q : ℕ) (hn : N ≤ n) (hlo : p + 129 * n ≤ q) (hhi : q ≤ 512 * n) :
      ∃ d ∈ Icc 1 n, Runs (S p q).val d (2 * n) := by
    apply block_run (hN.trans_le hn)
    · unfold S
      rw [card_image_of_injective _ hf.injective, Nat.card_Ico]
      omega
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hbound n hn i ((mem_Ico.mp hi).2.trans_le hhi)
  have hfreq : ∃ᶠ n in atTop, ∃ d ∈ Icc 1 N, Runs (S 0 (256 * n)).val d n := by
    rw [frequently_atTop]
    intro m
    suffices ∃ n ≥ N + m, ∃ d ∈ Icc 1 N, Runs (S 0 (256 * n)).val d n by
      obtain ⟨n, hn, h⟩ := this
      exact ⟨n, by omega, h⟩
    induction m with
    | zero =>
      obtain ⟨d, hd, a, ha⟩ := block N 0 (256 * N) le_rfl (by omega) (by omega)
      exact ⟨N, le_rfl, d, hd, a, fun i hi => ha i (by omega)⟩
    | succ m ih =>
      obtain ⟨n, hn, d, hd, hrun⟩ := ih
      obtain ⟨e, he, hnew⟩ := block n (256 * n) (256 * (2 * n)) (by omega) (by omega) (by omega)
      obtain ⟨he₁, he₂⟩ := mem_Icc.mp he
      obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
      refine ⟨2 * n, by omega, min d e, mem_Icc.mpr ⟨le_min hd₁ he₁, (min_le_left _ _).trans hd₂⟩,
        ?_⟩
      have hdis : Disjoint (S 0 (256 * n)) (S (256 * n) (256 * (2 * n))) := by
        apply (disjoint_image hf.injective).mpr
        exact disjoint_left.mpr fun i hi hi' =>
          ((mem_Ico.mp hi).2.not_ge (mem_Ico.mp hi').1)
      have h := join_runs he₁ he₂ hrun hnew
      rw [← disjUnion_val _ _ hdis, disjUnion_eq_union] at h
      unfold S at h
      rw [← image_union, Ico_union_Ico_eq_Ico (by omega) (by omega)] at h
      exact h
  obtain ⟨d, hd, h⟩ := (frequently_exists_finset _).mp hfreq
  refine ⟨d, (mem_Icc.mp hd).1, fun l => ?_⟩
  obtain ⟨n, hn, a, ha⟩ := frequently_atTop.mp h l
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨t, ht, he⟩ := ha i (hi.trans hn)
  let u : Finset ℕ := ⟨t, Multiset.nodup_of_le ht (S 0 (256 * n)).nodup⟩
  refine ⟨u, ?_, he.symm.trans (sum_val u)⟩
  intro x hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp (show x ∈ S 0 (256 * n) from Multiset.mem_of_le ht hx)
  exact ⟨j, rfl⟩

/-- If `h k` never exceeds the sum of previous terms by more than `B`, every integer up to
`B` plus the sum of the first `n` terms lies at most `B` above a subset sum of that prefix.
The induction generalizes the prefix argument in `MathlibExt.NumberTheory.BrownCompleteSequence`.
-/
private lemma prefix_net {h : ℕ → ℕ} {B : ℕ} (hb : ∀ k, h k ≤ (∑ i ∈ range k, h i) + B)
    (n x : ℕ) (hx : x ≤ (∑ i ∈ range n, h i) + B) :
    ∃ t ⊆ range n, (∑ i ∈ t, h i) ≤ x ∧ x ≤ (∑ i ∈ t, h i) + B := by
  induction n generalizing x with
  | zero => exact ⟨∅, empty_subset _, by simp, by simpa using hx⟩
  | succ n ih =>
    rw [sum_range_succ] at hx
    by_cases hle : x ≤ (∑ i ∈ range n, h i) + B
    · obtain ⟨t, ht, ht'⟩ := ih x hle
      exact ⟨t, ht.trans (range_subset_range.mpr n.le_succ), ht'⟩
    have hn := hb n
    obtain ⟨t, ht, hlo, hhi⟩ := ih (x - h n) (by omega)
    refine ⟨insert n t, insert_subset (mem_range.mpr n.lt_succ_self)
      (ht.trans (range_subset_range.mpr n.le_succ)), ?_⟩
    rw [sum_insert (fun hmem => notMem_range_self (ht hmem))]
    omega

/-- Every tail of the second sequence has subset sums with bounded gaps. -/
private lemma tail_net {g : ℕ → ℕ} (hg : StrictMono g) {N : ℕ}
    (hbound : ∀ n ≥ N, ∀ i < 512 * n, g i ≤ n ^ 2) (m : ℕ) :
    ∃ B : ℕ, ∀ x : ℕ, ∃ t : Finset ℕ, (∀ i ∈ t, m ≤ i) ∧
      (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i) + B := by
  let h := fun i => g (m + i)
  let M := 4 * (N + m + 1)
  have hlo (n : ℕ) : n * (n - 1) ≤ (∑ i ∈ range n, h i) * 2 := by
    rw [← sum_range_id_mul_two]
    exact Nat.mul_le_mul_right _ (sum_le_sum (fun i _ =>
      le_trans (Nat.le_add_left i m) (hg.id_le _)))
  have hb (k : ℕ) : h k ≤ (∑ i ∈ range k, h i) + h M := by
    by_cases hk : k ≤ M
    · exact (hg.monotone (Nat.add_le_add_left hk m)).trans (Nat.le_add_left _ _)
    have hq := hbound (k / 4) (by omega) (m + k) (by omega)
    have he := Nat.mul_le_mul (show 2 * (k / 4) ≤ k by omega) (show k / 4 ≤ k - 1 by omega)
    have hk' : 2 * g (m + k) ≤ k * (k - 1) :=
      (Nat.mul_le_mul_left 2 hq).trans (by rw [sq, ← mul_assoc]; exact he)
    have := hlo k
    change g (m + k) ≤ _
    omega
  refine ⟨h M, fun x => ?_⟩
  have hx : x ≤ (∑ i ∈ range (x + 2), h i) + h M := by
    have he := Nat.mul_le_mul (show 2 ≤ x + 2 by omega) (show x ≤ x + 2 - 1 by omega)
    have := he.trans (hlo (x + 2))
    omega
  obtain ⟨t, _, ht⟩ := prefix_net hb _ x hx
  refine ⟨t.image (m + ·), ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    omega
  · rw [sum_image (fun i _ j _ hij => Nat.add_left_cancel hij)]
    exact ht

/-- A finite initial segment already represents every residue attainable by a subset sum. -/
private lemma residue_reserve (g : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ m : ℕ, ∀ t : Finset ℕ, ∃ u ⊆ range m, (∑ i ∈ u, g i) ≡ (∑ i ∈ t, g i) [MOD d] := by
  have h : ∀ᶠ m in atTop, ∀ r ∈ range d, (∃ t : Finset ℕ, (∑ i ∈ t, g i) % d = r) →
      ∃ u ⊆ range m, (∑ i ∈ u, g i) % d = r := by
    rw [eventually_all_finset]
    intro r _
    by_cases h : ∃ t : Finset ℕ, (∑ i ∈ t, g i) % d = r
    · obtain ⟨t, ht⟩ := h
      filter_upwards [eventually_ge_atTop (t.sup id + 1)] with m hm
      intro _
      exact ⟨t, fun i hi => mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le
        (le_sup (f := id) hi)) hm), ht⟩
    · exact Eventually.of_forall fun _ hr => (h hr).elim
  obtain ⟨m, hm⟩ := h.exists
  exact ⟨m, fun t => hm _ (mem_range.mpr (Nat.mod_lt _ hd)) ⟨t, rfl⟩⟩

/-- Correct a tail sum by adjoining the complement of its residue representative in the
reserve. The result lies a bounded number of steps below the target on a fixed progression. -/
private lemma modular_net {g : ℕ → ℕ} (hg : StrictMono g) {N : ℕ}
    (hbound : ∀ n ≥ N, ∀ i < 512 * n, g i ≤ n ^ 2) {d : ℕ} (hd : 0 < d) :
    ∃ P L : ℕ, ∀ i : ℕ, ∃ t : Finset ℕ, ∃ j ≤ L, P + i * d = (∑ k ∈ t, g k) + j * d := by
  obtain ⟨m, hm⟩ := residue_reserve g hd
  obtain ⟨B, hB⟩ := tail_net hg hbound m
  let P := ∑ i ∈ range m, g i
  refine ⟨P, B + P, fun i => ?_⟩
  obtain ⟨t, ht, hlo, hhi⟩ := hB (i * d)
  obtain ⟨u, hu, he⟩ := hm t
  have hmod : (∑ k ∈ t, g k) ≡ (∑ k ∈ u, g k) + i * d [MOD d] := by
    exact he.symm.trans (by simp [Nat.ModEq])
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (hlo.trans (Nat.le_add_left _ _))).mp hmod
  have hsum : (∑ k ∈ range m \ u, g k) + (∑ k ∈ u, g k) = P := sum_sdiff hu
  have hdis : Disjoint (range m \ u) t := disjoint_left.mpr fun k hk hk' =>
    (mem_range.mp (mem_sdiff.mp hk).1).not_ge (ht k hk')
  rw [mul_comm d] at hj
  refine ⟨(range m \ u) ∪ t, j, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right j hd
    omega
  · rw [sum_union hdis]
    omega

/-- At square cutoffs the counting estimate bounds the increasing enumeration of `A`.
The possible term zero is harmless, since we only need a lower bound on the count. -/
private lemma enumerate_dense {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in atTop, 1024 * Real.sqrt n ≤ (A ∩ Set.Icc 1 n).ncard) :
    ∃ (f : ℕ → ℕ) (N : ℕ), StrictMono f ∧ (∀ i, f i ∈ A) ∧ 0 < N ∧
      ∀ n ≥ N, ∀ i < 1024 * n, f i ≤ n ^ 2 := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.mp hA
  let p := fun i => i ∈ A
  have hcount (n : ℕ) (hn : M ≤ n) : 1024 * n ≤ Nat.count p (n ^ 2 + 1) := by
    have h := hM (n ^ 2) (hn.trans (Nat.le_self_pow (by decide) _))
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] at h
    have hc : 1024 * n ≤ (A ∩ Set.Icc 1 (n ^ 2)).ncard := by exact_mod_cast h
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    refine hc.trans (Set.ncard_le_ncard ?_ (finite_toSet _))
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx.2.2), hx.1⟩
  have hinf : (Set.ofPred p).Infinite := by
    intro hfin
    have := (hcount (M + hfin.toFinset.card + 1) (by omega)).trans (Nat.count_le_card hfin _)
    omega
  refine ⟨Nat.nth p, M + 1, Nat.nth_strictMono hinf, Nat.nth_mem_of_infinite hinf,
    Nat.succ_pos _, fun n hn i hi => ?_⟩
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (hi.trans_le (hcount n (by omega))))

/--
Resolved true: Szemerédi and Vu proved Folkman's conjecture that there is an absolute `C` such that
every `A` with `|A ∩ [1, N]| ≥ C N^{1/2}` for large `N` is subcomplete (the bound `(2N)^{1/2}`
remains open). erdosproblems.com/344 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #344, https://www.erdosproblems.com/344 (status PROVED); P. Erdős and R. L.
Graham, Old and new problems and results in combinatorial number theory (1980), p. 54; resolution:
E. Szemerédi and V. H. Vu, Finite and infinite arithmetic progressions in sumsets, Ann. of Math.
(2006), 1-35; E. Szemerédi and V. Vu, Long arithmetic progressions in sumsets: thresholds and
bounds, J. Amer. Math. Soc. (2006), 119-169, Annals paper, abstract and Conjecture 1.3 (Folkman:
there is c such that every increasing A with A(n) ≥ c n^{1/2} is subcomplete), confirmed there; J.
Amer. Math. Soc. paper (arXiv:math/0507539), Theorem 9.4 (the same statement, proved in the Annals
paper); erdosproblems.com/344, https://www.erdosproblems.com/344.
-/
public theorem sqrtDenseSubcomplete_holds : sqrtDenseSubcomplete := by
  refine ⟨1024, by norm_num, fun A hA => ?_⟩
  obtain ⟨f, N, hf, hmem, hN, hb⟩ := enumerate_dense hA
  let g := fun i => f (2 * i + 1)
  have heven : StrictMono (fun i => f (2 * i)) := fun _ _ h => hf (by omega)
  have hodd : StrictMono g := fun _ _ h => hf (by omega)
  obtain ⟨d, hd, hrun⟩ := fixed_step heven hN (fun n hn i hi => hb n hn _ (by omega))
  obtain ⟨P, L, hnet⟩ := modular_net hodd (N := N) (fun n hn i hi => hb n hn _ (by omega)) hd
  obtain ⟨a, ha⟩ := hrun L
  refine ⟨a + P, d, hd, fun i => ?_⟩
  obtain ⟨t, j, hj, he⟩ := hnet i
  obtain ⟨s, hs, hs'⟩ := ha j hj
  have hdis : Disjoint s (t.image g) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨k, rfl⟩ := hs hx
    obtain ⟨l, _, hl⟩ := mem_image.mp hx'
    have h : 2 * l + 1 = 2 * k := hf.injective hl
    omega
  refine ⟨s ∪ t.image g, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨k, rfl⟩ := hs hx
      exact hmem _
    · obtain ⟨k, _, rfl⟩ := mem_image.mp hx
      exact hmem _
  · rw [sum_union hdis, sum_image hodd.injective.injOn, ← hs', add_assoc a P, he]
    omega

end MathlibExt.NumberTheory.SqrtDenseSubcompleteErdosProblem344Wanted
