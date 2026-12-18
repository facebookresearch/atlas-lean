/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sets without `k + 1` pairwise coprime integers (Erdős Problem 56)

The definitions
`MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted.NoPairwiseCoprimeSubset`,
`MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted.firstPrimesMultiples`, and
`MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted.firstPrimesMultiplesLargest`
express the proposed extremal bound.

## Main results

`MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted.firstPrimesMultiplesLargest_refuted` refutes [Erdős Problem 56](https://www.erdosproblems.com/56).
For `k = 212` and `N = p₂₀₉ · p₂₁₈`, the counterexample consists of all multiples in `{1, …, N}`
of the first 208 primes, together with the 36 products of two distinct primes among
`p₂₀₉, …, p₂₁₇`. Every pairwise coprime subset has at most `208 + 4 = 212` elements, so the set
has no 213 pairwise coprime elements. It has strictly more elements than the multiples in
`{1, …, N}` of the first 212 primes.

Source: T. F. Bloom, Erdős Problems, Problem #56, https://www.erdosproblems.com/56 (read 9 December
2026). UnsolvedMath record UM-30006702 (`EP-56`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

'Relatively prime' means pairwise coprime: the example (multiples of the first `k` primes) contains
`k + 1` integers with no common prime factor, such as `2, 3, 4` for `k = 2`, but no `k + 1` pairwise
coprime ones. 'Largest' is largest cardinality (Ahlswede and Khachatrian's `f(N, k)`); `p_k =
Nat.nth Nat.Prime (k - 1)` for `k ≥ 1`. Compared with the formal-conjectures statement
`ErdosProblems/56.lean` (equivalent; no code imported).

R. Ahlswede and L. H. Khachatrian, On extremal sets without coprimes,
Acta Arith. (1994), 89–99.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted

/-- No `k + 1` elements of `A` are pairwise coprime. -/
def NoPairwiseCoprimeSubset (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = k + 1 → ¬ (S : Set ℕ).Pairwise Nat.Coprime

open Classical in
/-- The numbers in `{1, …, N}` divisible by one of the first `k` primes `p₁ = 2, p₂ = 3, …, p_k`
(`p_{i+1} = Nat.nth Nat.Prime i`). -/
noncomputable def firstPrimesMultiples (N k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => ∃ i < k, Nat.nth Nat.Prime i ∣ m

/-- Erdős Problem 56: for `k ≥ 1` and `N ≥ p_k`, no subset of `{1, …, N}` without `k + 1`
pairwise coprime elements is larger than the set of multiples of the first `k` primes. -/
def firstPrimesMultiplesLargest : Prop :=
  ∀ k N : ℕ, 1 ≤ k → Nat.nth Nat.Prime (k - 1) ≤ N → ∀ A ⊆ Finset.Icc 1 N,
    NoPairwiseCoprimeSubset k A → A.card ≤ (firstPrimesMultiples N k).card

private lemma prime_count_chunk_0 :
    Nat.count (fun n => Nat.Prime (0 + n)) 100 = 25 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_1 :
    Nat.count (fun n => Nat.Prime (100 + n)) 100 = 21 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_2 :
    Nat.count (fun n => Nat.Prime (200 + n)) 100 = 16 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_3 :
    Nat.count (fun n => Nat.Prime (300 + n)) 100 = 16 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_4 :
    Nat.count (fun n => Nat.Prime (400 + n)) 100 = 17 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_5 :
    Nat.count (fun n => Nat.Prime (500 + n)) 100 = 14 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_6 :
    Nat.count (fun n => Nat.Prime (600 + n)) 100 = 16 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_7 :
    Nat.count (fun n => Nat.Prime (700 + n)) 100 = 14 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_8 :
    Nat.count (fun n => Nat.Prime (800 + n)) 100 = 15 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_9 :
    Nat.count (fun n => Nat.Prime (900 + n)) 100 = 14 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_10 :
    Nat.count (fun n => Nat.Prime (1000 + n)) 100 = 16 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_chunk_11 :
    Nat.count (fun n => Nat.Prime (1100 + n)) 100 = 12 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_1200 : Nat.count Nat.Prime 1200 = 196 := by
  have c1 : Nat.count Nat.Prime 100 = 25 := by simpa using prime_count_chunk_0
  have c2 : Nat.count Nat.Prime 200 = 46 := by
    rw [show 200 = 100 + 100 from rfl, Nat.count_add, c1, prime_count_chunk_1]
  have c3 : Nat.count Nat.Prime 300 = 62 := by
    rw [show 300 = 200 + 100 from rfl, Nat.count_add, c2, prime_count_chunk_2]
  have c4 : Nat.count Nat.Prime 400 = 78 := by
    rw [show 400 = 300 + 100 from rfl, Nat.count_add, c3, prime_count_chunk_3]
  have c5 : Nat.count Nat.Prime 500 = 95 := by
    rw [show 500 = 400 + 100 from rfl, Nat.count_add, c4, prime_count_chunk_4]
  have c6 : Nat.count Nat.Prime 600 = 109 := by
    rw [show 600 = 500 + 100 from rfl, Nat.count_add, c5, prime_count_chunk_5]
  have c7 : Nat.count Nat.Prime 700 = 125 := by
    rw [show 700 = 600 + 100 from rfl, Nat.count_add, c6, prime_count_chunk_6]
  have c8 : Nat.count Nat.Prime 800 = 139 := by
    rw [show 800 = 700 + 100 from rfl, Nat.count_add, c7, prime_count_chunk_7]
  have c9 : Nat.count Nat.Prime 900 = 154 := by
    rw [show 900 = 800 + 100 from rfl, Nat.count_add, c8, prime_count_chunk_8]
  have c10 : Nat.count Nat.Prime 1000 = 168 := by
    rw [show 1000 = 900 + 100 from rfl, Nat.count_add, c9, prime_count_chunk_9]
  have c11 : Nat.count Nat.Prime 1100 = 184 := by
    rw [show 1100 = 1000 + 100 from rfl, Nat.count_add, c10, prime_count_chunk_10]
  have c12 : Nat.count Nat.Prime 1200 = 196 := by
    rw [show 1200 = 1100 + 100 from rfl, Nat.count_add, c11, prime_count_chunk_11]
  exact c12

private lemma prime_count_tail_208 :
    Nat.count (fun n => Nat.Prime (1200 + n)) 89 = 12 := by
  norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]

private lemma prime_count_1289 : Nat.count Nat.Prime 1289 = 208 := by
  rw [show 1289 = 1200 + 89 from rfl, Nat.count_add, prime_count_1200, prime_count_tail_208]

private lemma nth_208 : Nat.nth Nat.Prime 208 = 1289 := by
  rw [← prime_count_1289]
  exact Nat.nth_count (by norm_num)

private lemma nth_215 : Nat.nth Nat.Prime 215 = 1321 := by
  have hr : Nat.count (fun n => Nat.Prime (1289 + n)) 32 = 7 := by
    norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]
  have hc : Nat.count Nat.Prime 1321 = 215 := by
    rw [show 1321 = 1289 + 32 from rfl, Nat.count_add, prime_count_1289, hr]
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private lemma nth_216 : Nat.nth Nat.Prime 216 = 1327 := by
  have hr : Nat.count (fun n => Nat.Prime (1289 + n)) 38 = 8 := by
    norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]
  have hc : Nat.count Nat.Prime 1327 = 216 := by
    rw [show 1327 = 1289 + 38 from rfl, Nat.count_add, prime_count_1289, hr]
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private lemma nth_217 : Nat.nth Nat.Prime 217 = 1361 := by
  have hr : Nat.count (fun n => Nat.Prime (1289 + n)) 72 = 9 := by
    norm_num [Nat.count, List.range_succ, List.countP_append, List.countP_cons]
  have hc : Nat.count Nat.Prime 1361 = 217 := by
    rw [show 1361 = 1289 + 72 from rfl, Nat.count_add, prime_count_1289, hr]
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private noncomputable def blockPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime (208 + i)

private noncomputable def bound : ℕ := blockPrime 0 * blockPrime 9

private def pairs : Finset (ℕ × ℕ) :=
  ((Finset.range 9).product (Finset.range 9)).filter fun x => x.1 < x.2

private noncomputable def pairProducts : Finset ℕ :=
  pairs.image fun x => blockPrime x.1 * blockPrime x.2

private def smallPairs : Finset (ℕ × ℕ) := pairs.filter fun x => x.1 < 4

private noncomputable def extraNumbers : Finset ℕ :=
  (Finset.range 4).image blockPrime ∪
    (Finset.range 4).image (fun i => blockPrime i ^ 2) ∪
    smallPairs.image (fun x => blockPrime x.1 * blockPrime x.2) ∪ {bound}

private lemma multiples_bound (N k : ℕ) (S : Finset ℕ)
    (hS : S ⊆ firstPrimesMultiples N k) (hpair : (S : Set ℕ).Pairwise Nat.Coprime) :
    S.card ≤ k := by
  classical
  have hex : ∀ x ∈ S, ∃ i < k, Nat.nth Nat.Prime i ∣ x :=
    fun x hx => (Finset.mem_filter.mp (hS hx)).2
  choose! f hf hd using hex
  calc
    S.card ≤ (Finset.range k).card := Finset.card_le_card_of_injOn f
      (fun x hx => Finset.mem_range.mpr (hf x hx)) (by
        intro x hx y hy heq
        by_contra hne
        have hdiv := Nat.dvd_gcd (hd x hx) (heq ▸ hd y hy)
        rw [(hpair hx hy hne).gcd_eq_one] at hdiv
        exact (Nat.prime_nth_prime _).not_dvd_one hdiv)
    _ = k := Finset.card_range k

private lemma mem_pairs {x : ℕ × ℕ} :
    x ∈ pairs ↔ x.1 < 9 ∧ x.2 < 9 ∧ x.1 < x.2 := by
  simp [pairs, and_assoc]

private lemma pair_product_injective :
    Set.InjOn (fun x : ℕ × ℕ => blockPrime x.1 * blockPrime x.2) (pairs : Set (ℕ × ℕ)) := by
  intro x hx y hy heq
  change blockPrime x.1 * blockPrime x.2 = blockPrime y.1 * blockPrime y.2 at heq
  have hx' := mem_pairs.mp hx
  have hy' := mem_pairs.mp hy
  have hinj : Function.Injective blockPrime := by
    intro i j h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  have hleft : blockPrime x.1 ∣ blockPrime y.1 * blockPrime y.2 :=
    by rw [← heq]; exact dvd_mul_right _ _
  have hright : blockPrime x.2 ∣ blockPrime y.1 * blockPrime y.2 :=
    by rw [← heq]; exact dvd_mul_left _ _
  rw [(show (blockPrime x.1).Prime from Nat.prime_nth_prime _).dvd_mul] at hleft
  rw [(show (blockPrime x.2).Prime from Nat.prime_nth_prime _).dvd_mul] at hright
  have hprime : ∀ i j, blockPrime i ∣ blockPrime j ↔ i = j := by
    intro i j
    rw [Nat.prime_dvd_prime_iff_eq
      (show (blockPrime i).Prime from Nat.prime_nth_prime _)
      (show (blockPrime j).Prime from Nat.prime_nth_prime _)]
    exact hinj.eq_iff
  simp only [hprime] at hleft hright
  obtain h | h := hleft <;> obtain h' | h' := hright <;> apply Prod.ext <;> omega

private lemma pairProducts_card : pairProducts.card = 36 := by
  classical
  rw [pairProducts, Finset.card_image_of_injOn pair_product_injective]
  decide

private lemma extraNumbers_card : extraNumbers.card ≤ 35 := by
  classical
  have hp : ((Finset.range 4).image blockPrime).card ≤ 4 :=
    Finset.card_image_le.trans (by simp)
  have hs : ((Finset.range 4).image (fun i => blockPrime i ^ 2)).card ≤ 4 :=
    Finset.card_image_le.trans (by simp)
  have hm : (smallPairs.image (fun x => blockPrime x.1 * blockPrime x.2)).card ≤ 26 :=
    Finset.card_image_le.trans (by decide)
  have h₁ := Finset.card_union_le ((Finset.range 4).image blockPrime)
    ((Finset.range 4).image (fun i => blockPrime i ^ 2))
  have h₂ := Finset.card_union_le
    ((Finset.range 4).image blockPrime ∪ (Finset.range 4).image (fun i => blockPrime i ^ 2))
    (smallPairs.image (fun x => blockPrime x.1 * blockPrime x.2))
  have h₃ := Finset.card_union_le
    ((Finset.range 4).image blockPrime ∪ (Finset.range 4).image (fun i => blockPrime i ^ 2) ∪
      smallPairs.image (fun x => blockPrime x.1 * blockPrime x.2)) {bound}
  simp only [Finset.card_singleton] at h₃
  dsimp [extraNumbers]
  omega

private lemma pairProducts_subset : pairProducts ⊆ Finset.Icc 1 bound := by
  intro x hx
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  have hij' := mem_pairs.mp hij
  have hi : blockPrime i ≤ blockPrime 7 :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by dsimp [blockPrime]; omega)
  have hj : blockPrime j ≤ blockPrime 8 :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by dsimp [blockPrime]; omega)
  have htop : blockPrime 7 * blockPrime 8 ≤ bound := by
    norm_num [blockPrime, bound, nth_208, nth_215, nth_216, nth_217]
  exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.prime_nth_prime _).pos
    (Nat.prime_nth_prime _).pos, (Nat.mul_le_mul hi hj).trans htop⟩

private lemma pairProducts_disjoint :
    Disjoint (firstPrimesMultiples bound 208) pairProducts := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hc
  obtain ⟨i, hi, hd⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
  rw [(Nat.prime_nth_prime i).dvd_mul] at hd
  have hi' : ∀ j, Nat.nth Nat.Prime i ≠ blockPrime j := by
    intro j heq
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
    omega
  rcases hd with hd | hd
  · exact hi' a ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _)
      (Nat.prime_nth_prime _)).mp hd)
  · exact hi' b ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _)
      (Nat.prime_nth_prime _)).mp hd)

private lemma pairProducts_bound (S : Finset ℕ) (hS : S ⊆ pairProducts)
    (hpair : (S : Set ℕ).Pairwise Nat.Coprime) : S.card ≤ 4 := by
  classical
  let support := fun x => (Finset.range 9).filter fun i => blockPrime i ∣ x
  have htwo : ∀ x ∈ S, 2 ≤ (support x).card := by
    intro x hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp (hS hx)
    have hij' := mem_pairs.mp hij
    apply Finset.one_lt_card.mpr
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij'.1, dvd_mul_right _ _⟩,
      j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij'.2.1, dvd_mul_left _ _⟩,
      ne_of_lt hij'.2.2⟩
  have hdis : (S : Set ℕ).PairwiseDisjoint support := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hdiv := Nat.dvd_gcd (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    rw [(hpair hx hy hne).gcd_eq_one] at hdiv
    exact (Nat.prime_nth_prime _).not_dvd_one hdiv
  have hunion : (S.biUnion support).card ≤ 9 :=
    (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
      Finset.filter_subset _ _)).trans (by simp)
  rw [Finset.card_biUnion hdis] at hunion
  have hsum := Finset.sum_le_sum htwo
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma factor_lower (x : ℕ) (hx : x ∈ Finset.Icc 1 bound)
    (hnot : x ∉ firstPrimesMultiples bound 208) (r : ℕ) (hr : r.Prime) (hd : r ∣ x) :
    blockPrime 0 ≤ r := by
  classical
  have hi : 208 ≤ Nat.count Nat.Prime r := by
    by_contra h
    apply hnot
    refine Finset.mem_filter.mpr ⟨hx, Nat.count Nat.Prime r, by omega, ?_⟩
    rwa [Nat.nth_count hr]
  calc
    blockPrime 0 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hi
    _ = r := Nat.nth_count hr

private lemma remaining_subset :
    firstPrimesMultiples bound 212 \ firstPrimesMultiples bound 208 ⊆ extraNumbers := by
  classical
  intro x hx
  obtain ⟨hxE, hxB⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxI, i, hi, hd⟩ := Finset.mem_filter.mp hxE
  have hiB : 208 ≤ i := by
    by_contra h
    exact hxB (Finset.mem_filter.mpr ⟨hxI, i, by omega, hd⟩)
  let a := i - 208
  have ha : a < 4 := by dsimp [a]; omega
  have hia : i = 208 + a := by dsimp [a]; omega
  have hq : blockPrime a ∣ x := by simpa [blockPrime, ← hia] using hd
  obtain ⟨m, hxm⟩ := hq
  have hle : blockPrime a * m ≤ bound := hxm ▸ (Finset.mem_Icc.mp hxI).2
  have hqa : blockPrime 0 ≤ blockPrime a :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hqpos : 0 < blockPrime 0 := (Nat.prime_nth_prime _).pos
  have hmpos : 0 < m := by
    have := (Finset.mem_Icc.mp hxI).1
    rw [hxm] at this
    nlinarith
  have hmle : m ≤ blockPrime 9 := by
    apply Nat.le_of_mul_le_mul_left (c := blockPrime 0) _ hqpos
    exact (Nat.mul_le_mul_right m hqa).trans hle
  have hfactors : ∀ r : ℕ, r.Prime → r ∣ m → blockPrime 0 ≤ r := by
    intro r hr hd
    apply factor_lower x hxI hxB r hr
    rw [hxm]
    exact dvd_mul_of_dvd_right hd _
  simp only [extraNumbers, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_singleton]
  by_cases hmone : m = 1
  · exact Or.inl (Or.inl (Or.inl ⟨a, ha, by simpa [hmone] using hxm.symm⟩))
  have hmprime : m.Prime := by
    by_contra h
    have hlo := hfactors m.minFac (Nat.minFac_prime hmone) (Nat.minFac_dvd m)
    have hsq := Nat.minFac_sq_le_self hmpos h
    have hgap : blockPrime 9 < blockPrime 0 ^ 2 := by
      norm_num [blockPrime, nth_208, nth_217]
    nlinarith
  let j := Nat.count Nat.Prime m
  have hjm : Nat.nth Nat.Prime j = m := Nat.nth_count hmprime
  have hjlo : 208 ≤ j := by
    by_contra h
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show j < 208 by omega)
    rw [hjm] at hlt
    exact (not_lt_of_ge (hfactors m hmprime (dvd_refl m))) hlt
  have hjhi : j ≤ 217 := by
    by_contra h
    have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 217 < j by omega)
    rw [hjm] at hlt
    exact (not_lt_of_ge hmle) hlt
  let b := j - 208
  have hb : b ≤ 9 := by dsimp [b]; omega
  have hmb : m = blockPrime b := by
    dsimp [blockPrime, b]
    rw [Nat.add_sub_of_le hjlo]
    exact hjm.symm
  rw [hmb] at hxm hle
  by_cases hb9 : b = 9
  · have ha0 : a = 0 := by
      by_contra h
      have hlt : blockPrime 0 < blockPrime a :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hp : 0 < blockPrime 9 := (Nat.prime_nth_prime _).pos
      rw [hb9] at hle
      dsimp [bound] at hle
      nlinarith
    exact Or.inr (by simpa [ha0, hb9, bound] using hxm)
  by_cases hab : a = b
  · exact Or.inl (Or.inl (Or.inr ⟨a, ha, by simpa [← hab, pow_two] using hxm.symm⟩))
  have hmem : ∃ z ∈ smallPairs, blockPrime z.1 * blockPrime z.2 = x := by
    by_cases hlt : a < b
    · exact ⟨(a, b), Finset.mem_filter.mpr
        ⟨mem_pairs.mpr ⟨by omega, by omega, hlt⟩, ha⟩, hxm.symm⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr
        ⟨mem_pairs.mpr ⟨by omega, by omega, by omega⟩, by omega⟩,
        by simpa [Nat.mul_comm] using hxm.symm⟩
  exact Or.inl (Or.inr hmem)

private lemma counterexample_free : NoPairwiseCoprimeSubset 212
    (firstPrimesMultiples bound 208 ∪ pairProducts) := by
  classical
  intro S hS hcard hpair
  have hsplit : S ∩ firstPrimesMultiples bound 208 ∪ S ∩ pairProducts = S := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
  have hB := multiples_bound bound 208 (S ∩ firstPrimesMultiples bound 208)
    Finset.inter_subset_right (fun _ hx _ hy hne =>
      hpair (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne)
  have hC := pairProducts_bound (S ∩ pairProducts) Finset.inter_subset_right
    (fun _ hx _ hy hne => hpair (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hne)
  have hsum := Finset.card_union_le (S ∩ firstPrimesMultiples bound 208) (S ∩ pairProducts)
  rw [hsplit] at hsum
  omega

private lemma counterexample_larger :
    (firstPrimesMultiples bound 212).card <
      (firstPrimesMultiples bound 208 ∪ pairProducts).card := by
  classical
  have hsub : firstPrimesMultiples bound 208 ⊆ firstPrimesMultiples bound 212 := by
    intro x hx
    obtain ⟨hxI, i, hi, hd⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxI, i, by omega, hd⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hrem := (Finset.card_le_card remaining_subset).trans extraNumbers_card
  rw [Finset.card_union_of_disjoint pairProducts_disjoint, pairProducts_card]
  omega

/--
It is not the case that for every $k \ge 1$ and every $N \ge p_k$, where $p_k$ is the $k$-th prime
($p_k$ = `Nat.nth Nat.Prime (k - 1)`), every set $A \subseteq \{1, \dots, N\}$ with no $k + 1$
pairwise coprime elements has at most as many elements as the set of integers in
$\{1, \dots, N\}$ divisible by one of the first $k$ primes.

Recorded as disproved in Erdős Problems (erdosproblems.com/56, read 9 December 2026), which
credits the disproof, for $k = 212$, to R. Ahlswede and L. H. Khachatrian, On extremal sets
without coprimes, Acta Arith. (1994), 89–99. The authors state this disproof in R. Ahlswede and
L. H. Khachatrian, Maximal sets of numbers not containing $k + 1$ pairwise coprime integers, Acta
Arith. (1995), 77–100, §1, and prove there (abstract) that for every $k$ and all $N$ sufficiently
large relative to $k$, no subset of $\{1, \dots, N\}$ without $k + 1$ pairwise coprime elements
is larger than the set of multiples of the first $k$ primes. Source: T. F. Bloom, Erdős Problems,
Problem #56, https://www.erdosproblems.com/56 (read 9 December 2026).
-/
public theorem firstPrimesMultiplesLargest_refuted : ¬ firstPrimesMultiplesLargest := by
  intro h
  have hN : Nat.nth Nat.Prime (212 - 1) ≤ bound := by
    calc
      Nat.nth Nat.Prime (212 - 1) ≤ Nat.nth Nat.Prime 217 :=
        Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
      _ ≤ bound := by norm_num [bound, blockPrime, nth_208, nth_217]
  have hsub : firstPrimesMultiples bound 208 ∪ pairProducts ⊆ Finset.Icc 1 bound :=
    Finset.union_subset (Finset.filter_subset _ _) pairProducts_subset
  exact (not_le_of_gt counterexample_larger) (h 212 bound (by omega) hN _ hsub counterexample_free)

end MathlibExt.NumberTheory.PairwiseCoprimeFreeSetsErdosProblem56Wanted
