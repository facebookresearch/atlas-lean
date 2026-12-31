/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import MathlibExt.NumberTheory.PrimeClusters.PrimeClusterDetection
import MathlibExt.NumberTheory.PrimeClusters.ProfileBounds
import MathlibExt.NumberTheory.PrimeCounting.MertensSecondTheorem
import Mathlib.Tactic

/-!
# Consecutive integers with equally many divisors (Erdős Problem 946)

There are infinitely many `n` with `τ(n) = τ(n + 1)`, where `τ(n)` is `n.divisors.card`.

The proof does not follow Heath-Brown. It has two ingredients.

* A local construction (`local_data`): shifts `h 0 < ⋯ < h (k - 1)`, a number `b` and a bound
  `B` such that, for `i < j`, the difference `h j - h i` divides `b + h i`, and the products
  over the primes `p ≤ B` of `v_p(b + h i) - v_p(b + h j) + 1` and of
  `v_p(b + h j) - v_p(b + h i) + 1` agree. At the primes up to `k` the valuations of `b + h i`
  increase with `i`, at as many primes above `k` they decrease, and the two contributions
  cancel. Every other prime dividing a difference divides only that difference, and one further
  prime for each index balances its contribution.
* A version of the Maynard–Tao theorem for the linear forms `(x + h i) / e i`, adapted from the
  prime cluster sieve of this library. The sieve weights are unchanged; only the prime counts
  are replaced.

When the cofactors `(x + h i) / e i` and `(x + h j) / e j` with `i < j` are large primes, the
number `n = (x + h i) / (h j - h i)` satisfies `τ(n) = τ(n + 1)`.

## References

* [T. F. Bloom, *Erdős Problems*, Problem #946](https://www.erdosproblems.com/946) (status
  PROVED).
* UnsolvedMath record UM-30007097 (`EP-946`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
* D. R. Heath-Brown, *The divisor function at consecutive integers*, Mathematika 31 (1984),
  141-149 (not read; unverified).
* J. Maynard, *Small gaps between primes*, Ann. of Math. (2) 181 (2015), 383-413 (not read;
  unverified).
-/

/-!
## Valuations and the local construction
-/

open Finset

namespace MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

/-- The valuation of `p ^ a` at the prime `p`. -/
private lemma fact_pow_self {p a : ℕ} (hp : p.Prime) : (p ^ a).factorization p = a := by
  rw [hp.factorization_pow, Finsupp.single_eq_same]

/-- For nonzero `c`, a congruence modulo `p ^ L` preserves a valuation at a prime `p` below `L`. -/
private lemma val_of_modEq {p L a c : ℕ} (hp : p.Prime) (hc : c ≠ 0)
    (hL : c.factorization p < L) (h : a ≡ c [MOD p ^ L]) :
    a.factorization p = c.factorization p := by
  set v := c.factorization p with hv
  have h1 : p ^ v ∣ c := Nat.ordProj_dvd c p
  have h2 : ¬ p ^ (v + 1) ∣ c := Nat.pow_succ_factorization_not_dvd hc hp
  have hd1 : p ^ v ∣ p ^ L := pow_dvd_pow p hL.le
  have hd2 : p ^ (v + 1) ∣ p ^ L := pow_dvd_pow p hL
  have ha : a ≠ 0 := by
    rintro rfl
    exact h2 (hd2.trans (Nat.modEq_zero_iff_dvd.mp h.symm))
  refine le_antisymm ?_ ((hp.pow_dvd_iff_le_factorization ha).mp ((h.dvd_iff hd1).mpr h1))
  by_contra hlt
  exact h2 ((h.dvd_iff hd2).mp ((hp.pow_dvd_iff_le_factorization ha).mpr (by omega)))

/-- `d ∣ y` and `d ∣ z` with `y ≤ z` give `d ∣ z - y`. -/
private lemma dvd_sub_of_le {d y z : ℕ} (hyz : y ≤ z) (hy : d ∣ y) (hz : d ∣ z) : d ∣ z - y :=
  (Nat.dvd_add_right hy).mp (by rwa [Nat.add_sub_cancel' hyz])

/-- For nonzero `y < z` with distinct valuations at a prime `p`, `z - y` has the smaller one. -/
private lemma val_sub_of_ne {p y z : ℕ} (hp : p.Prime) (hy : y ≠ 0) (hyz : y < z)
    (hne : y.factorization p ≠ z.factorization p) :
    (z - y).factorization p = min (y.factorization p) (z.factorization p) := by
  have hz : z ≠ 0 := by omega
  have hd : z - y ≠ 0 := by omega
  set a := y.factorization p with ha
  set c := z.factorization p with hc
  have hya : p ^ a ∣ y := Nat.ordProj_dvd y p
  have hzc : p ^ c ∣ z := Nat.ordProj_dvd z p
  have hy' : ¬ p ^ (a + 1) ∣ y := Nat.pow_succ_factorization_not_dvd hy hp
  have hz' : ¬ p ^ (c + 1) ∣ z := Nat.pow_succ_factorization_not_dvd hz hp
  have hmin : p ^ min a c ∣ z - y := dvd_sub_of_le hyz.le
    ((pow_dvd_pow p (min_le_left a c)).trans hya) ((pow_dvd_pow p (min_le_right a c)).trans hzc)
  refine le_antisymm ?_ ((hp.pow_dvd_iff_le_factorization hd).mp hmin)
  by_contra hlt
  have hs : p ^ (min a c + 1) ∣ z - y := (hp.pow_dvd_iff_le_factorization hd).mpr (by omega)
  rcases lt_or_gt_of_ne hne with hac | hac
  · rw [min_eq_left hac.le] at hs
    apply hy'
    have h1 : p ^ (a + 1) ∣ z := (pow_dvd_pow p hac).trans hzc
    have h2 := dvd_sub_of_le (Nat.sub_le z y) hs h1
    rwa [Nat.sub_sub_self hyz.le] at h2
  · rw [min_eq_right hac.le] at hs
    apply hz'
    have h1 : p ^ (c + 1) ∣ y := (pow_dvd_pow p hac).trans hya
    have h2 := dvd_add hs h1
    rwa [Nat.sub_add_cancel hyz.le] at h2

/-- Simultaneous congruences modulo the `L`-th powers of finitely many primes. -/
private lemma crt_prime_powers (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (L : ℕ) (t : ℕ → ℕ) :
    ∃ x : ℕ, ∀ q ∈ S, x ≡ t q [MOD q ^ L] := by
  have hs : ∀ q ∈ S, q ^ L ≠ 0 := fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero
  have pp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun q ↦ q ^ L) :=
    fun q hq q' hq' hne ↦ Nat.coprime_pow_primes L L (hS q hq) (hS q' hq') hne
  exact ⟨Nat.chineseRemainderOfFinset t (fun q ↦ q ^ L) S hs pp,
    (Nat.chineseRemainderOfFinset t (fun q ↦ q ^ L) S hs pp).2⟩

/-- `(c + T * u) ≡ c` modulo `T`. -/
private lemma add_mul_modEq (c T u : ℕ) : c + T * u ≡ c [MOD T] := by
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

/-- Given a residue modulo `T` and finitely many primes `p > n` not dividing `T`, some number
above any bound has that residue and avoids the classes of `v 0, …, v (n - 1)` modulo each of
these primes. -/
private lemma exists_avoiding {T n : ℕ} (hT : 0 < T) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ T ∧ n < p) (v : ℕ → ℕ) (r L : ℕ) :
    ∃ c : ℕ, L < c ∧ c ≡ r [MOD T] ∧ ∀ p ∈ S, ∀ m < n, ¬ c ≡ v m [MOD p] := by
  have hfree (p : ℕ) (hp : p ∈ S) : ∃ a < p, ∀ m < n, a ≠ v m % p := by
    have hc : ((range n).image fun m ↦ v m % p).card < (range p).card := by
      rw [card_range]
      exact card_image_le.trans_lt (by rw [card_range]; exact (hS p hp).2.2)
    obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨a, mem_range.mp ha, fun m hm he ↦ ha' (mem_image.mpr ⟨m, mem_range.mpr hm, he.symm⟩)⟩
  choose! a ha hav using hfree
  have hs : ∀ p ∈ S, id p ≠ 0 := fun p hp ↦ (hS p hp).1.ne_zero
  have pp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq hne ↦ (Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hne
  set c₀ := Nat.chineseRemainderOfFinset a id S hs pp with hc₀
  set M₀ := ∏ p ∈ S, p with hM₀
  have hMpos : 0 < M₀ := prod_pos fun p hp ↦ (hS p hp).1.pos
  have hcop : Nat.Coprime T M₀ := Nat.Coprime.prod_right fun p hp ↦
    (((hS p hp).1.coprime_iff_not_dvd).mpr (hS p hp).2.1).symm
  set c₁ := Nat.chineseRemainder hcop r c₀ with hc₁
  refine ⟨c₁ + T * (M₀ * (L + 1)), ?_, ?_, ?_⟩
  · have h1 : L + 1 ≤ M₀ * (L + 1) := Nat.le_mul_of_pos_left _ hMpos
    have h2 : M₀ * (L + 1) ≤ T * (M₀ * (L + 1)) := Nat.le_mul_of_pos_left _ hT
    omega
  · exact (add_mul_modEq _ _ _).trans c₁.2.1
  · intro p hp m hm hcm
    have hpM : p ∣ M₀ := dvd_prod_of_mem id hp
    have e1 : c₁ + T * (M₀ * (L + 1)) ≡ c₁ [MOD M₀] := by
      rw [show T * (M₀ * (L + 1)) = M₀ * (T * (L + 1)) by ring]
      exact add_mul_modEq _ _ _
    have e2 : c₁ + T * (M₀ * (L + 1)) ≡ a p [MOD p] :=
      ((e1.trans c₁.2.2).of_dvd hpM).trans (c₀.2 p hp)
    have e3 := e2.symm.trans hcm
    unfold Nat.ModEq at e3
    rw [Nat.mod_eq_of_lt (ha p hp)] at e3
    exact hav p hp m hm e3

/-- Indices `i < j` and `i' < j'` below `n` whose values are congruent modulo a prime `p ∤ T`
coincide: such a prime divides at most one of the differences. -/
private def Separated (T : ℕ) (h : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p, p.Prime → ¬ p ∣ T → ∀ i j i' j', i < j → j < n → i' < j' → j' < n →
    h i ≡ h j [MOD p] → h i' ≡ h j' [MOD p] → i = i' ∧ j = j'

/-- Strictly increasing values with prescribed residues modulo `T` such that every prime not
dividing `T` divides at most one of their differences. They are chosen one at a time, each new
value avoiding, modulo each prime dividing an earlier difference, all earlier values. -/
private lemma separated_values {T k : ℕ} (hT : 0 < T)
    (hbig : ∀ p, p.Prime → ¬ p ∣ T → k < p) (ρ : ℕ → ℕ) :
    ∀ n ≤ k, ∃ h : ℕ → ℕ, (∀ i j, i < j → j < n → h i < h j) ∧
      (∀ i < n, h i ≡ ρ i [MOD T]) ∧ Separated T h n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 0, fun i j _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
    intro p _ _ i j i' j' _ hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn
    obtain ⟨h, hmono, hres, hsep⟩ := ih (by omega)
    classical
    set X := ∑ m ∈ range n, h m with hXdef
    have hX (m : ℕ) (hm : m < n) : h m ≤ X :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hm)
    set S := (Nat.primesLE X).filter
      (fun p ↦ ¬ p ∣ T ∧ ∃ i < n, ∃ j < n, i < j ∧ h i ≡ h j [MOD p]) with hSdef
    have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ T ∧ n < p := by
      intro p hp
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hp
      have hpr := (Nat.mem_primesLE.mp h1).2
      exact ⟨hpr, h2, by have := hbig p hpr h2; omega⟩
    obtain ⟨c, hcX, hcρ, hcav⟩ := exists_avoiding hT S hS h (ρ n) X
    have hmem (p : ℕ) (hp : p.Prime) (hpT : ¬ p ∣ T) (i j : ℕ) (hij : i < j) (hj : j < n)
        (hc : h i ≡ h j [MOD p]) : p ∈ S := by
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_, hp⟩, hpT, i, by omega, j, hj, hij, hc⟩
      have hlt := hmono i j hij hj
      have hd : p ∣ h j - h i := (Nat.modEq_iff_dvd' hlt.le).mp hc
      exact (Nat.le_of_dvd (by omega) hd).trans ((Nat.sub_le _ _).trans (hX j hj))
    set h' : ℕ → ℕ := fun i ↦ if i < n then h i else c with hh'
    have e1 (i : ℕ) (hi : i < n) : h' i = h i := ite_eq_left hi
    have e2 (i : ℕ) (hi : ¬ i < n) : h' i = c := ite_eq_right hi
    refine ⟨h', ?_, ?_, ?_⟩
    · intro i j hij hj
      have hi : i < n := by omega
      rw [e1 i hi]
      by_cases hjn : j < n
      · rw [e1 j hjn]
        exact hmono i j hij hjn
      · rw [e2 j hjn]
        exact (hX i hi).trans_lt hcX
    · intro i hi
      by_cases hin : i < n
      · rw [e1 i hin]
        exact hres i hin
      · rw [e2 i hin, show i = n by omega]
        exact hcρ
    · intro p hp hpT i j i' j' hij hj hij' hj' hc hc'
      have hi : i < n := by omega
      have hi' : i' < n := by omega
      rw [e1 i hi] at hc
      rw [e1 i' hi'] at hc'
      by_cases hjn : j < n <;> by_cases hjn' : j' < n
      · rw [e1 j hjn] at hc
        rw [e1 j' hjn'] at hc'
        exact hsep p hp hpT i j i' j' hij hjn hij' hjn' hc hc'
      · rw [e1 j hjn] at hc
        rw [e2 j' hjn'] at hc'
        exact absurd hc'.symm (hcav p (hmem p hp hpT i j hij hjn hc) i' hi')
      · rw [e2 j hjn] at hc
        rw [e1 j' hjn'] at hc'
        exact absurd hc.symm (hcav p (hmem p hp hpT i' j' hij' hjn' hc') i hi)
      · rw [e2 j hjn] at hc
        rw [e2 j' hjn'] at hc'
        refine ⟨?_, by omega⟩
        by_contra hne
        have hii : h i ≡ h i' [MOD p] := hc.trans hc'.symm
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hcav p (hmem p hp hpT i i' hlt hi' hii) i hi hc.symm
        · exact hcav p (hmem p hp hpT i' i hlt hi hii.symm) i hi hc.symm

/-- `p ^ L * (u + 1) + c - u` plus `u` is congruent to `c` modulo `p ^ L`. -/
private lemma shift_target {p : ℕ} (L u c : ℕ) (hp : 0 < p) :
    p ^ L * (u + 1) + c - u + u ≡ c [MOD p ^ L] := by
  have hu : u ≤ p ^ L * (u + 1) := by
    have : 1 ≤ p ^ L := Nat.one_le_pow _ _ hp
    nlinarith
  rw [Nat.sub_add_cancel (by omega), add_comm]
  exact add_mul_modEq _ _ _

/-- The prescribed valuation of the `i`-th value at a designed prime `q`: ascending in `i` for
`q ≤ k`, descending for `q > k`. -/
private def level (k q i : ℕ) : ℕ := if q ≤ k then i else k - 1 - i

private lemma level_lt {k q i : ℕ} (hi : i < k) : level k q i < k := by
  unfold level
  split_ifs <;> omega

private lemma level_ne {k q i j : ℕ} (hij : i < j) (hj : j < k) :
    level k q i ≠ level k q j := by
  unfold level
  split_ifs <;> omega

/-- For a prime `p > k` some `s` has `p ∤ s + h m` for every `m < k`. -/
private lemma exists_avoid_residue {p k : ℕ} (hp : p.Prime) (hk : k < p) (h : ℕ → ℕ) :
    ∃ s : ℕ, ∀ m < k, ¬ p ∣ s + h m := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : ((range k).image fun m ↦ -((h m : ℕ) : ZMod p)).card <
      (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    exact card_image_le.trans_lt (by rw [card_range]; exact hk)
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨z.val, fun m hm hd ↦ hz (mem_image.mpr ⟨m, mem_range.mpr hm, ?_⟩)⟩
  have h0 : ((z.val + h m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at h0
  exact (eq_neg_of_add_eq_zero_left h0).symm

/-- The local construction. For `k ≥ 2` and every `D` there are strictly increasing values
`h 0 < ⋯ < h (k - 1)`, a number `b > 0` and a bound `B ≥ D, k, h i` such that, for `i < j < k`,
the difference `h j - h i` divides `b + h i`, and the products over the primes `p ≤ B` of
`v_p(b + h i) - v_p(b + h j) + 1` and of `v_p(b + h j) - v_p(b + h i) + 1` (truncated
subtraction) agree.

At the primes up to `k` the valuations of `b + h i` increase with `i`, at as many primes above `k`
they decrease, and the two contributions cancel. Every other prime dividing a difference divides
only that one difference; its contribution is balanced by one further prime for each index. -/
private theorem local_data (k D : ℕ) (hk : 2 ≤ k) :
    ∃ h : ℕ → ℕ, (∀ i j, i < j → j < k → h i < h j) ∧ ∃ b B : ℕ, 0 < b ∧ D ≤ B ∧ k ≤ B ∧
      (∀ i < k, h i ≤ B) ∧ (∀ i j, i < j → j < k → h j - h i ∣ b + h i) ∧
      ∀ i j, i < j → j < k →
        ∏ p ∈ Nat.primesLE B, ((b + h i).factorization p - (b + h j).factorization p + 1) =
        ∏ p ∈ Nat.primesLE B, ((b + h j).factorization p - (b + h i).factorization p + 1) := by
  classical
  -- Designed primes: all primes up to `k`, and as many primes above `k`.
  set U := Nat.primesLE k with hU
  obtain ⟨Dn, hDnsub, hDncard⟩ := (show {q : ℕ | q.Prime ∧ k < q}.Infinite from
    Set.infinite_of_forall_exists_gt fun a ↦ by
      obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (a + k + 1)
      exact ⟨p, ⟨hpr, by omega⟩, by omega⟩).exists_subset_card_eq U.card
  have hDn (q : ℕ) (hq : q ∈ Dn) : q.Prime ∧ k < q := hDnsub hq
  set Des := U ∪ Dn with hDes
  have hDesP (q : ℕ) (hq : q ∈ Des) : q.Prime := by
    rcases mem_union.mp hq with h | h
    · exact (Nat.mem_primesLE.mp h).2
    · exact (hDn q h).1
  set T := ∏ q ∈ Des, q ^ k with hTdef
  have hT0 : 0 < T := prod_pos fun q hq ↦ pow_pos (hDesP q hq).pos _
  have hqT (q : ℕ) (hq : q ∈ Des) : q ^ k ∣ T := dvd_prod_of_mem (fun q ↦ q ^ k) hq
  have hTdvd (p : ℕ) (hp : p.Prime) (hpT : p ∣ T) : p ∈ Des := by
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpT
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hDesP q hq)).mp (hp.dvd_of_dvd_pow hpq)]
  have hbig (p : ℕ) (hp : p.Prime) (hpT : ¬ p ∣ T) : k < p := by
    by_contra hle
    push Not at hle
    exact hpT ((dvd_pow_self p (by omega)).trans
      (hqT p (mem_union_left _ (Nat.mem_primesLE.mpr ⟨hle, hp⟩))))
  -- Residues realising the designed valuations, and separated values in these classes.
  choose ρ hρ using fun i ↦ crt_prime_powers Des hDesP k (fun q ↦ q ^ level k q i)
  obtain ⟨h, hmono, hhρ, hsep⟩ := separated_values hT0 hbig ρ k le_rfl
  have hinj (i j : ℕ) (hi : i < k) (hj : j < k) (he : h i = h j) : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hmono i j hlt hj).ne he
    · exact (hmono j i hlt hi).ne he.symm
  set Λ := k + T + ∑ m ∈ range k, h m with hΛ
  have hhΛ (m : ℕ) (hm : m < k) : h m ≤ Λ := by
    have := single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hm)
    omega
  have hDesΛ (q : ℕ) (hq : q ∈ Des) : q ≤ Λ := by
    have h1 : q ≤ q ^ k := Nat.le_self_pow (by omega) q
    have h2 : q ^ k ≤ T := Nat.le_of_dvd hT0 (hqT q hq)
    omega
  -- Fresh primes, one for each index.
  have hfinf : {p : ℕ | p.Prime ∧ Λ < p}.Infinite :=
    Set.infinite_of_forall_exists_gt fun a ↦ by
      obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (a + Λ + 1)
      exact ⟨p, ⟨hpr, by omega⟩, by omega⟩
  set r : ℕ → ℕ := Nat.nth (fun p ↦ p.Prime ∧ Λ < p) with hr
  have hrP (l : ℕ) : (r l).Prime ∧ Λ < r l := Nat.nth_mem_of_infinite hfinf l
  have hrinj : Function.Injective r := Nat.nth_injective hfinf
  set Fr := (range k).image r with hFr
  set B := D + Λ + ∑ l ∈ range k, r l with hB
  set P := Nat.primesLE B with hP
  have hΛB : Λ ≤ B := by omega
  have hrB (l : ℕ) (hl : l < k) : r l ≤ B := by
    have := single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hl)
    omega
  have hFrP : Fr ⊆ P := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨hrB l (mem_range.mp hl), (hrP l).1⟩
  have hDesP' : Des ⊆ P := fun q hq ↦
    Nat.mem_primesLE.mpr ⟨(hDesΛ q hq).trans hΛB, hDesP q hq⟩
  have hDesFr (p : ℕ) (hp : p ∈ Des) : p ∉ Fr := by
    intro hpF
    obtain ⟨l, -, rfl⟩ := mem_image.mp hpF
    have := hDesΛ _ hp
    have := (hrP l).2
    omega
  set Q := P \ (Des ∪ Fr) with hQ
  have hQP (p : ℕ) (hp : p ∈ Q) : p ∈ P ∧ p ∉ Des ∧ p ∉ Fr := by
    have := mem_sdiff.mp hp
    exact ⟨this.1, fun h' ↦ this.2 (mem_union_left _ h'), fun h' ↦ this.2 (mem_union_right _ h')⟩
  have hQprime (p : ℕ) (hp : p ∈ Q) : p.Prime := (Nat.mem_primesLE.mp (hQP p hp).1).2
  have hQT (p : ℕ) (hp : p ∈ Q) : ¬ p ∣ T := fun h' ↦ (hQP p hp).2.1 (hTdvd p (hQprime p hp) h')
  -- The unique pair of indices whose values are congruent modulo a prime of `Q`.
  let HasPair : ℕ → Prop := fun p ↦
    ∃ ij : ℕ × ℕ, ij.1 < ij.2 ∧ ij.2 < k ∧ h ij.1 ≡ h ij.2 [MOD p]
  let pr : ℕ → ℕ × ℕ := fun p ↦ if hp : HasPair p then hp.choose else (0, 0)
  let dd : ℕ → ℕ := fun p ↦
    if HasPair p then (h (pr p).2 - h (pr p).1).factorization p else 0
  let c : ℕ → ℕ → ℕ := fun p l ↦ if l = (pr p).1 ∨ l = (pr p).2 then 1 else dd p + 1
  have hc0 (p l : ℕ) : 0 < c p l := by
    simp only [c]
    split_ifs <;> omega
  let F : ℕ → ℕ := fun l ↦ 2 * ∏ p ∈ Q, c p l
  have hF2 (l : ℕ) : 2 ≤ F l := by
    have : 0 < ∏ p ∈ Q, c p l := prod_pos fun p _ ↦ hc0 p l
    simp only [F]
    omega
  set L := B + 1 + ∑ l ∈ range k, F l with hL
  have hFL (l : ℕ) (hl : l < k) : F l - 1 < L := by
    have := single_le_sum (f := F) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hl)
    omega
  have hL0 : L ≠ 0 := by omega
  have hkL : k ≤ L := by omega
  let av : ℕ → ℕ := fun p ↦
    if hex : ∃ s : ℕ, ∀ m < k, ¬ p ∣ s + h m then hex.choose else 0
  let tgt : ℕ → ℕ := fun p ↦
    if p ∈ Des then 0
    else if hl : ∃ l, l < k ∧ r l = p then
      p ^ L * (h hl.choose + 1) + p ^ (F hl.choose - 1) - h hl.choose
    else if HasPair p then
      p ^ L * (h (pr p).1 + 1) + (h (pr p).2 - h (pr p).1) - h (pr p).1
    else av p
  obtain ⟨b₀, hb₀⟩ := crt_prime_powers P (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) L tgt
  set b := b₀ + ∏ p ∈ P, p ^ L with hbdef
  have hb0 : 0 < b := by
    have : 0 < ∏ p ∈ P, p ^ L := prod_pos fun p hp ↦ pow_pos (Nat.mem_primesLE.mp hp).2.pos _
    omega
  have hbt (p : ℕ) (hp : p ∈ P) : b ≡ tgt p [MOD p ^ L] := by
    have hdv : p ^ L ∣ ∏ q ∈ P, q ^ L := dvd_prod_of_mem (fun q ↦ q ^ L) hp
    obtain ⟨t, ht⟩ := hdv
    have : b ≡ b₀ [MOD p ^ L] := by
      rw [hbdef, ht]
      exact add_mul_modEq _ _ _
    exact this.trans (hb₀ p hp)
  -- Valuations at the designed primes.
  have hVdes (p : ℕ) (hp : p ∈ Des) (m : ℕ) (hm : m < k) :
      (b + h m).factorization p = level k p m := by
    have hpr := hDesP p hp
    have h1 : b ≡ 0 [MOD p ^ k] := by
      have := hbt p (hDesP' hp)
      simp only [tgt, ite_eq_left hp] at this
      exact this.of_dvd (pow_dvd_pow p hkL)
    have h2 : h m ≡ p ^ level k p m [MOD p ^ k] :=
      ((hhρ m hm).of_dvd (hqT p hp)).trans (hρ m p hp)
    have h3 : b + h m ≡ p ^ level k p m [MOD p ^ k] := by
      simpa using h1.add h2
    rw [val_of_modEq hpr (pow_ne_zero _ hpr.ne_zero)
      (by rw [fact_pow_self hpr]; exact level_lt hm) h3, fact_pow_self hpr]
  -- Valuations at the fresh primes.
  have hVfr (l : ℕ) (hl : l < k) (m : ℕ) (hm : m < k) :
      (b + h m).factorization (r l) = if m = l then F l - 1 else 0 := by
    have hpr := (hrP l).1
    have hpΛ := (hrP l).2
    have hpDes : r l ∉ Des := fun h' ↦ by have := hDesΛ _ h'; omega
    have hex : ∃ l', l' < k ∧ r l' = r l := ⟨l, hl, rfl⟩
    have hch : hex.choose = l := hrinj hex.choose_spec.2
    have hpP : r l ∈ P := hFrP (mem_image_of_mem r (mem_range.mpr hl))
    have h1 : b + h l ≡ r l ^ (F l - 1) [MOD r l ^ L] := by
      have := (hbt (r l) hpP).add_right (h l)
      simp only [tgt, ite_eq_right hpDes, dite_eq_left hex, hch] at this
      exact this.trans (shift_target L (h l) _ hpr.pos)
    by_cases hml : m = l
    · rw [ite_eq_left hml, hml, val_of_modEq hpr (pow_ne_zero _ hpr.ne_zero)
        (by rw [fact_pow_self hpr]; exact hFL l hl) h1, fact_pow_self hpr]
    · rw [ite_eq_right hml]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      have hpl : r l ∣ b + h l := (h1.dvd_iff (dvd_pow_self _ hL0)).mpr
        (dvd_pow_self _ (by have := hF2 l; omega))
      have hc : h m ≡ h l [MOD r l] := Nat.ModEq.add_left_cancel' b
        ((Nat.modEq_zero_iff_dvd.mpr hdvd).trans (Nat.modEq_zero_iff_dvd.mpr hpl).symm)
      exact hml (hinj m l hm hl (hc.eq_of_lt_of_lt (by have := hhΛ m hm; omega)
        (by have := hhΛ l hl; omega)))
  -- Valuations at the remaining primes.
  have hpairP (p : ℕ) (hp : HasPair p) :
      (pr p).1 < (pr p).2 ∧ (pr p).2 < k ∧ h (pr p).1 ≡ h (pr p).2 [MOD p] := by
    simp only [pr, dite_eq_left hp]
    exact hp.choose_spec
  have huniq (p : ℕ) (hpQ : p ∈ Q) (hp : HasPair p) (i j : ℕ) (hij : i < j) (hj : j < k)
      (hc : h i ≡ h j [MOD p]) : i = (pr p).1 ∧ j = (pr p).2 := by
    obtain ⟨h1, h2, h3⟩ := hpairP p hp
    exact hsep p (hQprime p hpQ) (hQT p hpQ) i j _ _ hij hj h1 h2 hc h3
  have hVQ (p : ℕ) (hpQ : p ∈ Q) (m : ℕ) (hm : m < k) :
      (b + h m).factorization p = if m = (pr p).1 ∨ m = (pr p).2 then dd p else 0 := by
    obtain ⟨hpP, hpDes, hpFr⟩ := hQP p hpQ
    have hpr := hQprime p hpQ
    have hkp := hbig p hpr (hQT p hpQ)
    have hnf : ¬ ∃ l, l < k ∧ r l = p := fun ⟨l, hl, hlp⟩ ↦
      hpFr (hlp ▸ mem_image_of_mem r (mem_range.mpr hl))
    by_cases hp : HasPair p
    · obtain ⟨h1, h2, h3⟩ := hpairP p hp
      have hlt := hmono _ _ h1 h2
      have hg0 : h (pr p).2 - h (pr p).1 ≠ 0 := by omega
      have hdd : dd p = (h (pr p).2 - h (pr p).1).factorization p := by
        simp only [dd, ite_eq_left hp]
      have hgL : (h (pr p).2 - h (pr p).1).factorization p < L := by
        have := Nat.factorization_lt p hg0
        have : h (pr p).2 - h (pr p).1 ≤ B :=
          (Nat.sub_le _ _).trans ((hhΛ _ h2).trans hΛB)
        omega
      have hb1 : b + h (pr p).1 ≡ h (pr p).2 - h (pr p).1 [MOD p ^ L] := by
        have := (hbt p hpP).add_right (h (pr p).1)
        simp only [tgt, ite_eq_right hpDes, dite_eq_right hnf, ite_eq_left hp] at this
        exact this.trans (shift_target L _ _ hpr.pos)
      have hpg : p ∣ h (pr p).2 - h (pr p).1 := (Nat.modEq_iff_dvd' hlt.le).mp h3
      have hpip : p ∣ b + h (pr p).1 := (hb1.dvd_iff (dvd_pow_self p hL0)).mpr hpg
      by_cases hmi : m = (pr p).1
      · rw [ite_eq_left (Or.inl hmi), hmi, hdd, val_of_modEq hpr hg0 hgL hb1]
      by_cases hmj : m = (pr p).2
      · rw [ite_eq_left (Or.inr hmj), hmj, hdd]
        have hb2 : b + h (pr p).2 ≡ 2 * (h (pr p).2 - h (pr p).1) [MOD p ^ L] := by
          have : b + h (pr p).2 = b + h (pr p).1 + (h (pr p).2 - h (pr p).1) := by omega
          rw [this, two_mul]
          exact hb1.add_right _
        have h2g : (2 * (h (pr p).2 - h (pr p).1)).factorization p =
            (h (pr p).2 - h (pr p).1).factorization p := by
          rw [Nat.factorization_mul (by norm_num) hg0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦ by
              have := Nat.le_of_dvd (by norm_num) h2; omega), zero_add]
        rw [val_of_modEq hpr (by omega) (by rw [h2g]; exact hgL) hb2, h2g]
      · rw [ite_eq_right (by tauto)]
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have hc : h m ≡ h (pr p).1 [MOD p] := Nat.ModEq.add_left_cancel' b
          ((Nat.modEq_zero_iff_dvd.mpr hdvd).trans (Nat.modEq_zero_iff_dvd.mpr hpip).symm)
        rcases lt_or_gt_of_ne hmi with hlt' | hlt'
        · exact hmi (huniq p hpQ hp m _ hlt' (by omega) hc).1
        · exact hmj (huniq p hpQ hp _ m hlt' hm hc.symm).2
    · have hdd : dd p = 0 := by simp only [dd, ite_eq_right hp]
      rw [hdd, ite_self]
      have hex := exists_avoid_residue hpr hkp h
      have hb1 : b ≡ av p [MOD p ^ L] := by
        have := hbt p hpP
        simpa only [tgt, ite_eq_right hpDes, dite_eq_right hnf, ite_eq_right hp] using this
      have hav : ∀ m < k, ¬ p ∣ av p + h m := by
        simp only [av, dite_eq_left hex]
        exact hex.choose_spec
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      exact hav m hm ((((hb1.of_dvd (dvd_pow_self p hL0)).add_right (h m)).dvd_iff
        dvd_rfl).mp hdvd)
  -- Divisibility of `b + h i` by the differences.
  have hdiv (i j : ℕ) (hij : i < j) (hj : j < k) : h j - h i ∣ b + h i := by
    have hlt := hmono i j hij hj
    have hg0 : h j - h i ≠ 0 := by omega
    have hb0' : b + h i ≠ 0 := by omega
    refine (Nat.factorization_prime_le_iff_dvd hg0 hb0').mp fun p hp ↦ ?_
    by_cases hpg : p ∣ h j - h i
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hpg]
      exact Nat.zero_le _
    have hpg' : p ≤ h j - h i := Nat.le_of_dvd (by omega) hpg
    have hpP : p ∈ P := Nat.mem_primesLE.mpr
      ⟨hpg'.trans ((Nat.sub_le _ _).trans ((hhΛ j hj).trans hΛB)), hp⟩
    have hsub : b + h j - (b + h i) = h j - h i := by omega
    by_cases hpD : p ∈ Des
    · have hne : (b + h i).factorization p ≠ (b + h j).factorization p := by
        rw [hVdes p hpD i (by omega), hVdes p hpD j hj]
        exact level_ne hij hj
      rw [← hsub, val_sub_of_ne hp hb0' (by omega) hne]
      exact min_le_left _ _
    · have hpFr : p ∉ Fr := by
        intro h'
        obtain ⟨l, -, rfl⟩ := mem_image.mp h'
        have := (hrP l).2
        have := hhΛ j hj
        omega
      have hpQ : p ∈ Q := mem_sdiff.mpr ⟨hpP, fun h' ↦ (mem_union.mp h').elim hpD hpFr⟩
      have hc : h i ≡ h j [MOD p] := (Nat.modEq_iff_dvd' hlt.le).mpr hpg
      have hHas : HasPair p := ⟨(i, j), hij, hj, hc⟩
      obtain ⟨hu1, hu2⟩ := huniq p hpQ hHas i j hij hj hc
      rw [hVQ p hpQ i (by omega), ite_eq_left (Or.inl hu1)]
      have hdd : dd p = (h j - h i).factorization p := by
        simp only [dd, ite_eq_left hHas, ← hu1, ← hu2]
      rw [hdd]
  -- The two products agree.
  have hDnP : Dn ⊆ P := fun q hq ↦ hDesP' (mem_union_right _ hq)
  have hUP : U ⊆ P := fun q hq ↦ hDesP' (mem_union_left _ hq)
  have hQsub : Q ⊆ P := sdiff_subset
  have hfr (m : ℕ) (hm : m < k) :
      ∏ p ∈ P, (if p ∈ Fr then (if p = r m then F m else 1) else 1) = F m := by
    rw [prod_ite_mem, inter_eq_right.mpr hFrP, prod_ite_eq' Fr (r m),
      ite_eq_left (mem_image_of_mem r (mem_range.mpr hm))]
  have hprod (i j : ℕ) (hij : i < j) (hj : j < k) :
      ∏ p ∈ P, ((b + h i).factorization p - (b + h j).factorization p + 1) =
      ∏ p ∈ P, ((b + h j).factorization p - (b + h i).factorization p + 1) := by
    have hi : i < k := by omega
    set ai : ℕ → ℕ := fun p ↦ (if p ∈ Dn then j - i + 1 else 1) *
      (if p ∈ Fr then (if p = r i then F i else 1) else 1) *
      (if p ∈ Q then c p j else 1) with hai
    set aj : ℕ → ℕ := fun p ↦ (if p ∈ U then j - i + 1 else 1) *
      (if p ∈ Fr then (if p = r j then F j else 1) else 1) *
      (if p ∈ Q then c p i else 1) with haj
    have key (p : ℕ) (hp : p ∈ P) :
        ((b + h i).factorization p - (b + h j).factorization p + 1) * aj p =
        ((b + h j).factorization p - (b + h i).factorization p + 1) * ai p := by
      by_cases hpD : p ∈ Des
      · have hpF := hDesFr p hpD
        have hpQ : p ∉ Q := fun h' ↦ (hQP p h').2.1 hpD
        rw [hVdes p hpD i hi, hVdes p hpD j hj]
        by_cases hpU : p ∈ U
        · have hpk : p ≤ k := (Nat.mem_primesLE.mp hpU).1
          have hpDn : p ∉ Dn := fun h' ↦ by have := (hDn p h').2; omega
          simp only [ai, aj, level, ite_eq_left hpk, ite_eq_left hpU, ite_eq_right hpDn,
            ite_eq_right hpF, ite_eq_right hpQ]
          rw [show i - j + 1 = 1 by omega]
          ring
        · have hpDn : p ∈ Dn := (mem_union.mp hpD).resolve_left hpU
          have hpk : ¬ p ≤ k := by have := (hDn p hpDn).2; omega
          simp only [ai, aj, level, ite_eq_right hpk, ite_eq_right hpU, ite_eq_left hpDn,
            ite_eq_right hpF, ite_eq_right hpQ]
          rw [show k - 1 - j - (k - 1 - i) + 1 = 1 by omega,
            show k - 1 - i - (k - 1 - j) + 1 = j - i + 1 by omega]
          ring
      by_cases hpF : p ∈ Fr
      · obtain ⟨l, hl, rfl⟩ := mem_image.mp hpF
        have hl' := mem_range.mp hl
        have hpQ : r l ∉ Q := fun h' ↦ (hQP _ h').2.2 hpF
        have hpU : r l ∉ U := fun h' ↦ hpD (mem_union_left _ h')
        have hpDn : r l ∉ Dn := fun h' ↦ hpD (mem_union_right _ h')
        rw [hVfr l hl' i hi, hVfr l hl' j hj]
        simp only [ai, aj, ite_eq_left hpF, ite_eq_right hpQ, ite_eq_right hpU,
          ite_eq_right hpDn, hrinj.eq_iff]
        have hFl := hF2 l
        by_cases hil : i = l
        · subst hil
          have hjl : ¬ j = i := by omega
          rw [ite_eq_left rfl, ite_eq_right hjl, ite_eq_left rfl, ite_eq_right (Ne.symm hjl),
            show F i - 1 - 0 + 1 = F i by omega, show 0 - (F i - 1) + 1 = 1 by omega]
          ring
        · by_cases hjl : j = l
          · subst hjl
            rw [ite_eq_right hil, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hil),
              show F j - 1 - 0 + 1 = F j by omega, show 0 - (F j - 1) + 1 = 1 by omega]
            ring
          · rw [ite_eq_right hil, ite_eq_right hjl, ite_eq_right (Ne.symm hil),
              ite_eq_right (Ne.symm hjl)]
      · have hpQ : p ∈ Q := mem_sdiff.mpr ⟨hp, fun h' ↦ (mem_union.mp h').elim hpD hpF⟩
        have hpU : p ∉ U := fun h' ↦ hpD (mem_union_left _ h')
        have hpDn : p ∉ Dn := fun h' ↦ hpD (mem_union_right _ h')
        rw [hVQ p hpQ i hi, hVQ p hpQ j hj]
        simp only [ai, aj, c, ite_eq_left hpQ, ite_eq_right hpU, ite_eq_right hpDn,
          ite_eq_right hpF]
        split_ifs <;> simp
    have hsum : (∏ p ∈ P, ((b + h i).factorization p - (b + h j).factorization p + 1)) *
        ∏ p ∈ P, aj p =
        (∏ p ∈ P, ((b + h j).factorization p - (b + h i).factorization p + 1)) *
        ∏ p ∈ P, ai p := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl key
    have hAi : ∏ p ∈ P, ai p = (j - i + 1) ^ Dn.card * F i * ∏ p ∈ Q, c p j := by
      simp only [ai]
      rw [prod_mul_distrib, prod_mul_distrib, hfr i hi, prod_ite_mem, inter_eq_right.mpr hDnP,
        prod_const, prod_ite_mem, inter_eq_right.mpr hQsub]
    have hAj : ∏ p ∈ P, aj p = (j - i + 1) ^ U.card * F j * ∏ p ∈ Q, c p i := by
      simp only [aj]
      rw [prod_mul_distrib, prod_mul_distrib, hfr j hj, prod_ite_mem, inter_eq_right.mpr hUP,
        prod_const, prod_ite_mem, inter_eq_right.mpr hQsub]
    have hAeq : ∏ p ∈ P, ai p = ∏ p ∈ P, aj p := by
      rw [hAi, hAj, hDncard]
      simp only [F]
      ring
    have hApos : 0 < ∏ p ∈ P, aj p := by
      rw [hAj]
      have := hF2 j
      have : 0 < ∏ p ∈ Q, c p i := prod_pos fun p _ ↦ hc0 p i
      positivity
    rw [hAeq] at hsum
    exact Nat.eq_of_mul_eq_mul_right hApos hsum
  exact ⟨h, hmono, b, B, hb0, by omega, by omega, fun i hi ↦ (hhΛ i hi).trans hΛB, hdiv, hprod⟩

end MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

/-!
## The profile gain with finitely many omitted numbers

The profile bounds of the prime cluster sieve omit one prime. The linear forms below need one
omitted prime for each form, so here a finite set of numbers whose reciprocals sum to at most one
is omitted instead.
-/

namespace MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

open Finset Filter MetaMathlibExt MathlibExt.NumberTheory.PrimeClusters

/-- Primes up to `N` not dividing `W` and outside `E`. -/
private def sievePrimesSet (W : ℕ) (E : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (N.primesLE \ W.primeFactors) \ E

/-- The normalisation `exp(γ - 2 - ∑_{p ∣ W} 1 / p) log Y` of the profile, where `γ` is the
Meissel–Mertens constant. -/
private noncomputable def profileScale (W Y : ℕ) : ℝ :=
  Real.exp (meisselMertensConstant - 2 - ∑ p ∈ W.primeFactors, 1 / (p : ℝ)) * Real.log Y

private lemma reciprocal_sdiff (P E : Finset ℕ) (hE : ∑ e ∈ E, 1 / (e : ℝ) ≤ 1) :
    (∑ p ∈ P, 1 / (p : ℝ)) - 1 ≤ ∑ p ∈ P \ E, 1 / (p : ℝ) := by
  have h1 : ∑ p ∈ P, 1 / (p : ℝ) = ∑ p ∈ P \ E, 1 / (p : ℝ) + ∑ p ∈ P ∩ E, 1 / (p : ℝ) := by
    rw [← sum_union (disjoint_sdiff_inter P E), sdiff_union_inter]
  have h2 : ∑ p ∈ P ∩ E, 1 / (p : ℝ) ≤ ∑ e ∈ E, 1 / (e : ℝ) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ by positivity)
  linarith

private lemma reciprocal_bounds (W : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ E : Finset ℕ, ∑ e ∈ E, 1 / (e : ℝ) ≤ 1 →
      profileScale W N ≤ Real.exp (∑ p ∈ sievePrimesSet W E N, 1 / (p : ℝ)) ∧
      Real.exp (∑ p ∈ sievePrimesSet W E N, 1 / (p : ℝ)) ≤ 27 * profileScale W N := by
  have hm := tendsto_sum_primesLE_one_div_sub_log_log
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop W,
    hm.eventually (gt_mem_nhds (show meisselMertensConstant < meisselMertensConstant + 1 by
      linarith)), hm.eventually (lt_mem_nhds
        (show meisselMertensConstant - 1 < meisselMertensConstant by linarith))] with N hn hw hu hl
  intro E hE
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hs : W.primeFactors ⊆ N.primesLE := fun p h ↦ Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors h).trans hw, Nat.prime_of_mem_primeFactors h⟩
  have he : profileScale W N = Real.exp (meisselMertensConstant - 2 -
      ∑ p ∈ W.primeFactors, 1 / (p : ℝ) + Real.log (Real.log N)) := by
    rw [profileScale, Real.exp_add, Real.exp_log hp]
  rw [he]
  unfold sievePrimesSet
  constructor
  · rw [Real.exp_le_exp]
    refine le_trans ?_ (reciprocal_sdiff _ _ hE)
    rw [sum_sdiff_eq_sub hs]
    linarith
  · have he3 : Real.exp 3 ≤ 27 := by
      rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans_eq (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he3 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    refine le_trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)) ?_
    rw [sum_sdiff_eq_sub hs]
    linarith

private lemma scale_bounds (r W : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ E : Finset ℕ, ∑ e ∈ E, 1 / (e : ℝ) ≤ 1 → ∀ j : Fin r,
      let F := scaleFactor (sievePrimesSet W E (Y ^ (2 ^ r))) Y j
      profileScale W Y * 2 ^ j.val ≤ F ∧ F ≤ 27 * profileScale W Y * 2 ^ j.val := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (reciprocal_bounds W)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with Y hy hY
  intro E hE j
  let m := Y ^ (2 ^ j.val)
  have hm : m ≤ Y ^ (2 ^ r) := Nat.pow_le_pow_right hY
    (Nat.pow_le_pow_right (by decide) j.isLt.le)
  have hf : (sievePrimesSet W E (Y ^ (2 ^ r))).filter (· ≤ m) = sievePrimesSet W E m := by
    ext p
    unfold sievePrimesSet
    simp only [mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨⟨⟨_,hp⟩,hw⟩,he⟩,hl⟩ ↦ ⟨⟨⟨hl,hp⟩,hw⟩,he⟩,
      fun ⟨⟨⟨hl,hp⟩,hw⟩,he⟩ ↦ ⟨⟨⟨⟨hl.trans hm,hp⟩,hw⟩,he⟩,hl⟩⟩
  have he : profileScale W m = profileScale W Y * 2 ^ j.val := by
    unfold profileScale m
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have h := hN m (hy.trans (Nat.le_self_pow (by positivity) _)) E hE
  rw [he, ← mul_assoc] at h
  unfold m at hf
  simp only [scaleFactor, hf]
  exact h

/-- With at most one selected index among `n`, the sum of `A` over the selected index and `C`
over the others is at most `A + n C`. -/
private lemma sum_select_le {n : ℕ} {S : Finset (Fin n)} (hs : S.card ≤ 1) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (∑ i, if i ∈ S then A else C) ≤ A + n * C := by
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : ((univ.filter (· ∈ S)).card : ℝ) ≤ 1 := by
    have : (univ.filter (· ∈ S)).card ≤ S.card := by
      rw [filter_mem_eq_inter, univ_inter]
    exact_mod_cast this.trans hs
  have h2 : ((univ.filter (fun i ↦ i ∉ S)).card : ℝ) ≤ n := by
    have := card_filter_le (univ : Finset (Fin n)) (fun i ↦ i ∉ S)
    rw [card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  nlinarith

private lemma moment_estimate {r Y W : ℕ} {E : Finset ℕ} (hr : 0 < r) (hy : 1 < Y)
    (hz : 1 ≤ profileScale W Y)
    (hf : ∀ j : Fin r, let F := scaleFactor (sievePrimesSet W E (Y ^ (2 ^ r))) Y j
                       profileScale W Y * 2 ^ j.val ≤ F ∧ F ≤ 27 * profileScale W Y * 2 ^ j.val)
    (hp : ∀ p ∈ sievePrimesSet W E (Y ^ (2 ^ r)), 8 * 2 ^ r ≤ p)
    (hd : ∑ p ∈ sievePrimesSet W E (Y ^ (2 ^ r)), localLoss (2 ^ r) p ≤ 1 / 100) :
    let P := sievePrimesSet W E (Y ^ (2 ^ r))
    ∃ J : ℝ, 1 ≤ J ∧ profileMoment P (sieveRadius r Y) Y r (∅ : Finset (Fin (2 ^ r))) ≤
      2 * J ^ (2 ^ r : ℕ) ∧ ∀ i : Fin (2 ^ r),
        J ^ (2 ^ r : ℕ) * (r : ℝ) ^ 2 * profileScale W Y / 864 ≤
          profileMoment P (sieveRadius r Y) Y r {i} := by
  let P := sievePrimesSet W E (Y ^ (2 ^ r))
  let F : Fin r → ℝ := scaleFactor P Y
  let J := ordinaryMass F
  let z := profileScale W Y
  have hz' : 0 < z := zero_lt_one.trans_le hz
  have hy' : 0 < Y := by omega
  have hR := le_sieveRadius hr hy'
  obtain ⟨hj,hu,hi,hc⟩ := scale_masses hr F hz'.le (fun j ↦ (hf j).1) (fun j ↦ (hf j).2)
  have hj' : 1 ≤ J := hz.trans hj
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ 8 * Fintype.card (Fin (2 ^ r)) ≤ p ∧
      p ≤ sieveRadius r Y := by
    obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
    exact ⟨hpr, by simpa using hp p h, hl.trans hR⟩
  have hcost : 4 * (r : ℝ) * (27 * z) ≤ J * (108 * r) := by
    linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) r)]
  have hbud (S : Finset (Fin (2 ^ r))) (hs : S.card ≤ 1) :
      64 * Real.log Y * (∑ i, if i ∈ S then (2:ℝ) * 2 ^ r else 108 * r) ≤
        Real.log (sieveRadius r Y) := by
    have hsum := sum_select_le hs (A := (2:ℝ) * 2 ^ r) (C := 108 * r) (by positivity)
      (by positivity)
    have hlog := Real.log_natCast_nonneg Y
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    rw [sieveRadius, Nat.cast_pow, Real.log_pow]
    push_cast at hsum ⊢
    have hx : 0 ≤ (2:ℝ) ^ r * Real.log Y := by positivity
    have h1 := mul_le_mul_of_nonneg_left hr' hx
    calc 64 * Real.log Y * (∑ i, if i ∈ S then (2:ℝ) * 2 ^ r else 108 * r)
        ≤ 64 * Real.log Y * (2 * 2 ^ r + 2 ^ r * (108 * r)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 8192 * 2 ^ r * r * Real.log Y := by nlinarith
  have hb (S : Finset (Fin (2 ^ r))) (hs : S.card ≤ 1) :=
    profileMoment_bounds hy' (hy.trans_le ((Nat.le_self_pow (by positivity) Y).trans hR)) hP hs
      (by simpa using hd) (hc.trans hcost) (hbud S hs)
  refine ⟨J,hj',?_,?_⟩
  · simpa [J,F,P] using (hb ∅ (by simp)).1
  intro i
  refine le_trans ?_ (hb {i} (by simp)).2
  have hm : ∏ j : Fin (2 ^ r), (if j ∈ ({i} : Finset _) then selectedMass F else J) =
      selectedMass F * J ^ (2 ^ r - 1 : ℕ) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    simp [prod_ite_of_false, card_erase_of_mem]
  change _ ≤ (∏ j, if j ∈ ({i} : Finset _) then selectedMass F else J) / 2
  rw [hm]
  have hk : (2 ^ r : ℕ) = 2 ^ r - 1 + 1 :=
    (Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))).symm
  have he : J ^ (2 ^ r : ℕ) = J ^ (2 ^ r - 1 : ℕ) * J := by
    rw [← pow_succ, ← hk]
  rw [he]
  have hj0 : 0 < J := lt_of_lt_of_le zero_lt_one hj'
  have hj1 : J ≤ 432 * z := by linarith
  calc
    _ ≤ J ^ (2 ^ r - 1 : ℕ) * (432 * z) * (r : ℝ) ^ 2 * z / 864 := by gcongr
    _ = (r : ℝ) ^ 2 * z ^ 2 * J ^ (2 ^ r - 1 : ℕ) / 2 := by ring
    _ ≤ _ := by gcongr

/-- Uniform gain after conditioning on one of `2^r` prime shifts, omitting any finite set `E` of
numbers whose reciprocals sum to at most one. -/
private theorem profile_gain_set :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 0 < r → ∃ D : ℕ, ∀ W : ℕ, 0 < W →
      (∀ p : ℕ, p.Prime → p ≤ D → p ∣ W) →
      ∀ᶠ Y : ℕ in atTop, ∀ E : Finset ℕ, ∑ e ∈ E, 1 / (e : ℝ) ≤ 1 →
        let P := sievePrimesSet W E (Y ^ (2 ^ r))
        let R := sieveRadius r Y
        ∃ J : ℝ, 1 ≤ J ∧ profileMoment P R Y r (∅ : Finset (Fin (2 ^ r))) ≤ 2 * J ∧
          ∀ i : Fin (2 ^ r), J * c * (r : ℝ) ^ 2 * (W.totient / (W : ℝ)) * Real.log Y ≤
            profileMoment P R Y r {i} := by
  refine ⟨Real.exp (meisselMertensConstant - 2) / 864, by positivity, fun r hr ↦ ?_⟩
  obtain ⟨D,hD⟩ := exists_loss_cutoff (2 ^ r)
  refine ⟨max D (8 * 2 ^ r),fun W hW hw ↦ ?_⟩
  have hlY := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,
    (hlY.const_mul_atTop (Real.exp_pos (meisselMertensConstant - 2 -
      ∑ p ∈ W.primeFactors, 1 / (p : ℝ)))).eventually_ge_atTop 1,
    scale_bounds r W] with Y hy hz hf
  intro E hE
  let P := sievePrimesSet W E (Y ^ (2 ^ r))
  have hp (p : ℕ) (h : p ∈ P) : max D (8 * 2 ^ r) < p := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1
    have hpr := (Nat.mem_primesLE.mp h1).2
    exact lt_of_not_ge fun hl ↦ h2 (Nat.mem_primeFactors.mpr ⟨hpr,hw p hpr hl,hW.ne'⟩)
  obtain ⟨J,hj,hu,hl⟩ := moment_estimate hr hy hz (hf E hE)
    (fun p h ↦ (le_max_right ..).trans (hp p h).le)
    (hD P fun p h ↦ (le_max_left ..).trans_lt (hp p h))
  refine ⟨J ^ (2 ^ r : ℕ), one_le_pow₀ hj, hu, fun i ↦ le_trans ?_ (hl i)⟩
  -- `φ(W) / W = ∏_{p ∣ W} (1 - 1/p) ≤ ∏_{p ∣ W} e^{-1/p}`.
  have htot : (W.totient : ℝ) / W ≤ Real.exp (-∑ p ∈ W.primeFactors, 1 / (p : ℝ)) := by
    rw [DuffinSchaeffer.cast_totient_eq_mul_prod, mul_div_cancel_left₀ _
      (by positivity : (W : ℝ) ≠ 0), ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun p hp ↦ ?_) fun p _ ↦ ?_
    · have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      rw [sub_nonneg]
      exact div_le_one_of_le₀ h1 (by linarith)
    · have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  have hsplit : profileScale W Y = Real.exp (meisselMertensConstant - 2) *
      Real.exp (-∑ p ∈ W.primeFactors, 1 / (p : ℝ)) * Real.log Y := by
    rw [profileScale, ← Real.exp_add, sub_eq_add_neg]
  have hlog := Real.log_natCast_nonneg Y
  have hj' : 0 < J := zero_lt_one.trans_le hj
  rw [hsplit]
  calc
    _ = J ^ (2 ^ r : ℕ) * (r : ℝ) ^ 2 * (Real.exp (meisselMertensConstant - 2) *
        ((W.totient : ℝ) / W) * Real.log Y) / 864 := by ring
    _ ≤ _ := by gcongr

end MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts


/-!
## Prime values of linear forms in the prime cluster sieve

The sieve weights of the prime cluster sieve only see the classes of `x + h i` modulo primes
that do not divide the presieving modulus `W`. For a divisor `e i` of `W` the prime count for
the shift `h i` is replaced here by a count of the primes `(x + h i) / e i`.
-/

namespace MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

open Finset Filter MetaMathlibExt MathlibExt.NumberTheory.PrimeClusters

/-- The class `b` modulo `q` makes `(x + u) / e` an integer that is a unit modulo `q / e`. -/
private def FormOK (e u q : ℕ) (b : ZMod q) : Prop :=
  e ∣ q ∧ e ∣ (b + (u : ZMod q)).val ∧ ((b + (u : ZMod q)).val / e).Coprime (q / e)

open Classical in
/-- The model count for the primes `(x + u) / e` with `x` in a class modulo `q`. -/
private noncomputable def formMain (X : ℝ) (e u q : ℕ) (b : ZMod q) : ℝ :=
  if FormOK e u q b then X / ((q / e).totient : ℝ) else 0

/-- The weight of the prime `(x + u) / e` at scale `N / e`. -/
private noncomputable def formWeight (N e u x : ℕ) : ℝ :=
  if e ∣ x + u then primeWeight ((N : ℝ) / e) ((x + u) / e) else 0

private lemma modEq_div {a b m c : ℕ} (h : a ≡ b [MOD m]) (ha : c ∣ a) (hb : c ∣ b)
    (hm : c ∣ m) (hc : 0 < c) : a / c ≡ b / c [MOD m / c] := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨m', rfl⟩ := hm
  rw [Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc]
  exact Nat.ModEq.mul_left_cancel' hc.ne' h

private lemma respectsSlots_form {ι : Type*} [DecidableEq ι] (P : Finset ℕ)
    (h : ι → ℕ) (X : ℝ) {e : ℕ} (he : 0 < e) (j : ι)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ e.Coprime p ∧ Function.Injective (fun i ↦ (h i : ZMod p))) :
    RespectsSlots P {j} h (formMain X e (h j)) := by
  intro p hP q hq hc a i
  obtain ⟨hpr, hep, hinj⟩ := hp p hP
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (q * p) := ⟨(Nat.mul_pos hq hpr.pos).ne'⟩
  obtain ⟨hbq, hbp⟩ := (adjoinShift_eq hc a (h i) (adjoinShift hc a (h i)).val).mp
    (ZMod.natCast_zmod_val _).symm
  have hcq : (adjoinShift hc a (h i) + (h j : ZMod (q * p))).val ≡ (a + (h j : ZMod q)).val
      [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_val,
      ZMod.cast_add (dvd_mul_right q p), ZMod.cast_natCast (dvd_mul_right q p),
      ZMod.cast_eq_val, ← hbq]
  have hcp : ((adjoinShift hc a (h i) + (h j : ZMod (q * p))).val : ZMod p) =
      (h j : ZMod p) - h i := by
    rw [ZMod.natCast_val, ZMod.cast_add (dvd_mul_left p q), ZMod.cast_natCast (dvd_mul_left p q),
      ZMod.cast_eq_val, ← hbp]
    ring
  have hdq : e ∣ q * p ↔ e ∣ q :=
    ⟨fun h' ↦ hep.dvd_of_dvd_mul_right h', fun h' ↦ dvd_mul_of_dvd_left h' p⟩
  have hqp (heq : e ∣ q) : q * p / e = q / e * p := by
    obtain ⟨t, rfl⟩ := heq
    rw [Nat.mul_div_cancel_left t he, mul_assoc, Nat.mul_div_cancel_left _ he]
  have hA : FormOK e (h j) (q * p) (adjoinShift hc a (h i)) ↔ FormOK e (h j) q a ∧ i ≠ j := by
    unfold FormOK
    generalize (adjoinShift hc a (h i) + (h j : ZMod (q * p))).val = c' at hcq hcp ⊢
    generalize (a + (h j : ZMod q)).val = c at hcq ⊢
    by_cases heq : e ∣ q
    swap
    · exact ⟨fun h' ↦ absurd (hdq.mp h'.1) heq, fun h' ↦ absurd h'.1.1 heq⟩
    have hdc : e ∣ c' ↔ e ∣ c := hcq.dvd_iff heq
    by_cases hec : e ∣ c
    swap
    · exact ⟨fun h' ↦ absurd (hdc.mp h'.2.1) hec, fun h' ↦ absurd h'.1.2.1 hec⟩
    have hec' := hdc.mpr hec
    have hmod := modEq_div hcq hec' hec heq he
    have hqe : (q / e).Coprime p := Nat.Coprime.coprime_div_left hc heq
    have hcop1 : (c' / e).Coprime (q / e) ↔ (c / e).Coprime (q / e) := by
      unfold Nat.Coprime
      rw [hmod.gcd_eq]
    have hcop2 : (c' / e).Coprime p ↔ i ≠ j := by
      rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
      have h1 : p ∣ c' / e ↔ p ∣ c' := by
        conv_rhs => rw [← Nat.mul_div_cancel' hec']
        exact (Nat.Coprime.dvd_mul_left hep.symm).symm
      rw [h1, ← ZMod.natCast_eq_zero_iff, hcp, sub_eq_zero]
      constructor
      · intro h' hij
        exact h' (by rw [hij])
      · intro h' h''
        exact h' (hinj h'').symm
    have hcop : (c' / e).Coprime (q * p / e) ↔ (c / e).Coprime (q / e) ∧ i ≠ j := by
      rw [hqp heq, Nat.coprime_mul_iff_right, hcop1, hcop2]
    rw [hcop]
    exact ⟨fun h' ↦ ⟨⟨heq, hec, h'.2.2.1⟩, h'.2.2.2⟩,
      fun h' ↦ ⟨hdq.mpr heq, hec', h'.1.2.2, h'.2⟩⟩
  have htot (heq : e ∣ q) :
      (((q * p / e).totient : ℕ) : ℝ) = (q / e).totient * ((p : ℝ) - 1) := by
    rw [hqp heq, Nat.totient_mul (Nat.Coprime.coprime_div_left hc heq), Nat.totient_prime hpr,
      Nat.cast_mul, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
  unfold formMain
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one]
  by_cases hij : i = j
  · rw [ite_eq_right (fun h' ↦ (hA.mp h').2 hij), ite_eq_left hij]
  rw [ite_eq_right hij]
  by_cases h1 : FormOK e (h j) q a
  · rw [ite_eq_left (hA.mpr ⟨h1, hij⟩), ite_eq_left h1, htot h1.1, div_div]
  · rw [ite_eq_right (fun h' ↦ h1 (hA.mp h').1), ite_eq_right h1, zero_div]

/-- `primeError` is a supremum of absolute values, hence nonnegative. -/
private lemma zero_le_primeError (X : ℝ) (q : ℕ) : 0 ≤ primeError X q := by
  unfold primeError
  exact Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma classSum_formWeight {N e u q : ℕ} (hn : 0 < N) (he : 0 < e) (heq : e ∣ q)
    (hq : 0 < q) (hu : 4 * u ≤ N) (b : ZMod q) :
    classSum N b (formWeight N e u) =
      if e ∣ (b + (u : ZMod q)).val then
        primeProgression ((N : ℝ) / e) ((((b + (u : ZMod q)).val / e : ℕ) : ZMod (q / e)))
      else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hmem (x : ℕ) : b = (x : ZMod q) ↔ x + u ≡ (b + (u : ZMod q)).val [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add]
    constructor
    · rintro rfl
      rfl
    · intro h'
      exact (add_right_cancel h').symm
  generalize (b + (u : ZMod q)).val = c at hmem ⊢
  have hX : 0 < (N : ℝ) / e := by positivity
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  split_ifs with hec
  swap
  · unfold classSum
    refine sum_eq_zero fun x _ ↦ ?_
    split_ifs with hbx
    · have : ¬ e ∣ x + u := fun h' ↦ hec ((((hmem x).mp hbx).dvd_iff heq).mp h')
      simp [formWeight, this]
    · rfl
  have hf (x : ℕ) (hx : (if b = (x : ZMod q) then formWeight N e u x else 0) ≠ 0) :
      b = (x : ZMod q) ∧ e ∣ x + u ∧ primeWeight ((N : ℝ) / e) ((x + u) / e) ≠ 0 := by
    by_cases hbx : b = (x : ZMod q)
    · rw [ite_eq_left hbx] at hx
      by_cases hd : e ∣ x + u
      · rw [formWeight, ite_eq_left hd] at hx
        exact ⟨hbx, hd, hx⟩
      · rw [formWeight, ite_eq_right hd] at hx
        exact absurd rfl hx
    · rw [ite_eq_right hbx] at hx
      exact absurd rfl hx
  unfold classSum primeProgression
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ (x + u) / e) ?_ ?_ ?_ ?_
  · intro x _ hx
    obtain ⟨_, _, hw⟩ := hf x hx
    obtain ⟨_, _, hlt⟩ := primeWeight_support hX hw
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt.le))
  · intro x₁ _ h₁ x₂ _ h₂ h12
    have := (Nat.div_left_inj (hf x₁ h₁).2.1 (hf x₂ h₂).2.1).mp h12
    omega
  · intro n _ hn'
    have hg : ((c / e : ℕ) : ZMod (q / e)) = (n : ZMod (q / e)) ∧
        primeWeight ((N : ℝ) / e) n ≠ 0 := by
      by_cases hcn : ((c / e : ℕ) : ZMod (q / e)) = (n : ZMod (q / e))
      · rw [ite_eq_left hcn] at hn'
        exact ⟨hcn, hn'⟩
      · rw [ite_eq_right hcn] at hn'
        exact absurd rfl hn'
    obtain ⟨hcn, hw⟩ := hg
    obtain ⟨_, hlo, hhi⟩ := primeWeight_support hX hw
    have hhi' : e * n < N := by
      have : (e : ℝ) * n < N := by
        rw [lt_div_iff₀ he'] at hhi
        linarith
      exact_mod_cast this
    have hlo' : N < 4 * (e * n) := by
      have : (N : ℝ) < 4 * (e * n) := by
        rw [div_div, div_lt_iff₀ (by positivity)] at hlo
        linarith
      exact_mod_cast this
    have hun : u < e * n := by omega
    have hxu : e * n - u + u = e * n := Nat.sub_add_cancel hun.le
    have hdx : e ∣ e * n - u + u := by rw [hxu]; exact dvd_mul_right e n
    have hquo : (e * n - u + u) / e = n := by rw [hxu, Nat.mul_div_cancel_left n he]
    have hbx : b = ((e * n - u : ℕ) : ZMod q) := by
      rw [hmem, hxu]
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcn
      have h2 := h1.mul_left' e
      rw [Nat.mul_div_cancel' hec, Nat.mul_div_cancel' heq] at h2
      exact h2.symm
    refine ⟨e * n - u, mem_range.mpr (by omega), ?_, hquo⟩
    rw [ite_eq_left hbx, formWeight, ite_eq_left hdx, hquo]
    exact hw
  · intro x _ hx
    obtain ⟨hbx, hd, _⟩ := hf x hx
    rw [ite_eq_left hbx, formWeight, ite_eq_left hd]
    have hm := modEq_div ((hmem x).mp hbx) hd hec heq he
    rw [ite_eq_left ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm.symm)]

private lemma form_error {N e u q : ℕ} (hn : 0 < N) (he : 0 < e) (heq : e ∣ q) (hq : 0 < q)
    (hu : 4 * u ≤ N) (hqN : 4 * q ≤ N) (b : ZMod q) :
    |classSum N b (formWeight N e u) - formMain (triangleMass ((N : ℝ) / e)) e u q b| ≤
      primeError ((N : ℝ) / e) (q / e) := by
  have hqe : 0 < q / e := Nat.div_pos (Nat.le_of_dvd hq heq) he
  have : NeZero (q / e) := ⟨hqe.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hqX : ((q / e : ℕ) : ℝ) ≤ (N : ℝ) / e / 4 := by
    rw [Nat.cast_div heq he'.ne', div_div, div_le_div_iff₀ he' (by positivity)]
    have : (4 * q : ℝ) ≤ N := by exact_mod_cast hqN
    nlinarith
  rw [classSum_formWeight hn he heq hq hu b]
  unfold formMain FormOK
  split_ifs with h1 h2 h2
  · have hu' : IsUnit ((((b + (u : ZMod q)).val / e : ℕ)) : ZMod (q / e)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr h2.2.2
    have := primeProgression_error (q := q / e) (X := (N : ℝ) / e) (by positivity) hqX
      ((((b + (u : ZMod q)).val / e : ℕ)) : ZMod (q / e))
    rwa [ite_eq_left hu'] at this
  · have hnu : ¬ IsUnit ((((b + (u : ZMod q)).val / e : ℕ)) : ZMod (q / e)) :=
      fun h' ↦ h2 ⟨heq, h1, (ZMod.isUnit_iff_coprime _ _).mp h'⟩
    have := primeProgression_error (q := q / e) (X := (N : ℝ) / e) (by positivity) hqX
      ((((b + (u : ZMod q)).val / e : ℕ)) : ZMod (q / e))
    rwa [ite_eq_right hnu] at this
  · exact absurd h2.2.1 h1
  · simpa using zero_le_primeError ((N : ℝ) / e) (q / e)

/-- A sieve modulus `W ∏_{p ∈ d} p`, built from a short set `d` of primes of `P`, is positive and
at most `R ^ 4` when `0 < W ≤ R`. -/
private lemma sieveModuli_mem_Icc {P : Finset ℕ} {W R q : ℕ} (hw : 0 < W) (hr : W ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : q ∈ sieveModuli P W R) : 0 < q ∧ q ≤ R ^ 4 := by
  simp only [sieveModuli, shortSubsets, mem_image, mem_filter, mem_powerset] at hq
  obtain ⟨d, ⟨hdP, hdR⟩, rfl⟩ := hq
  refine ⟨Nat.mul_pos hw (prod_pos fun p h ↦ (hp p (hdP h)).pos), ?_⟩
  calc W * ∏ p ∈ d, p ≤ R * R ^ 2 := Nat.mul_le_mul hr hdR
    _ = R ^ 3 := by ring
    _ ≤ R ^ 4 := Nat.pow_le_pow_right (hw.trans_le hr) (by norm_num)

private lemma sieveModuli_dvd {P : Finset ℕ} {W R q : ℕ} (hq : q ∈ sieveModuli P W R) :
    W ∣ q := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp hq
  exact dvd_mul_right _ _

/-- For large `R`, every set `P` of primes up to `R` has `exp (∑_{p ∈ P} 1 / p) ≤ (log R) ^ 2`. -/
private lemma exp_reciprocal_le_log_sq :
    ∀ᶠ R : ℕ in atTop, ∀ P : Finset ℕ, P ⊆ R.primesLE →
      Real.exp (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log R ^ 2 := by
  have hm := tendsto_sum_primesLE_one_div_sub_log_log.eventually
    (gt_mem_nhds (show meisselMertensConstant < meisselMertensConstant + 1 by linarith))
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hm, eventually_gt_atTop 1,
    hl.eventually_ge_atTop (Real.exp (meisselMertensConstant + 1))] with R hr hr' he
  intro P hP
  have hlog := Real.log_pos (show (1:ℝ) < R by exact_mod_cast hr')
  simp only [Function.comp_apply] at he
  have hsum : ∑ p ∈ P, 1 / (p : ℝ) ≤ Real.log (Real.log R) + (meisselMertensConstant + 1) := by
    refine (sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)).trans ?_
    linarith
  calc Real.exp (∑ p ∈ P, 1 / (p : ℝ))
      ≤ Real.exp (Real.log (Real.log R) + (meisselMertensConstant + 1)) :=
        Real.exp_le_exp.mpr hsum
    _ = Real.log R * Real.exp (meisselMertensConstant + 1) := by
        rw [Real.exp_add, Real.exp_log hlog]
    _ ≤ Real.log R * Real.log R := mul_le_mul_of_nonneg_left he hlog.le
    _ = Real.log R ^ 2 := (sq _).symm

open scoped Pointwise in
/-- The averaged discrepancy of the primes `(x + u) / e` over the sieve moduli. -/
private lemma form_discrepancy (k r W e M : ℕ) (hW : 0 < W) (he : 0 < e) (heW : e ∣ W) :
    ∀ᶠ R : ℕ in atTop, ∃ e' : ℕ, e'.Prime ∧ max W M < e' ∧
      ∀ P : Finset ℕ, P ⊆ R.primesLE → e' ∉ P →
        (∑ u : Fin k → Fin r, profileWeight u) ^ 2 *
          (Real.exp (6 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ)) *
            ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * k) *
              primeError (((R ^ 100 : ℕ) : ℝ) / e) (q / e)) ≤ ((R ^ 100 : ℕ) : ℝ) / W := by
  set B := (∑ u : Fin k → Fin r, profileWeight u) ^ 2 with hB
  set T : ℝ := (e.divisors.card : ℝ) ^ (8 * k) with hT
  have hB0 : 0 ≤ B := sq_nonneg _
  have hT0 : 0 ≤ T := by positivity
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hN : Tendsto (fun R : ℕ ↦ ((R ^ 100 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0))
  have hX : Tendsto (fun R : ℕ ↦ ((R ^ 100 : ℕ) : ℝ) / e) atTop atTop :=
    hN.atTop_div_const he'
  have hlX := Real.tendsto_log_atTop.comp hX
  filter_upwards [eventually_ge_atTop W, exp_reciprocal_le_log_sq,
    hX.eventually (weighted_prime_error (12 * k + 1) (8 * k) W M hW),
    hX.eventually_ge_atTop (e : ℝ),
    hlX.eventually_ge_atTop (B * 2 ^ (12 * k) * T * W + 1)] with R hr hf hwe hXe hlog
  obtain ⟨e', he'p, hem, hs⟩ := hwe
  refine ⟨e', he'p, hem, fun P hP hne ↦ ?_⟩
  simp only [Function.comp_apply] at hlog
  set N : ℝ := ((R ^ 100 : ℕ) : ℝ) with hNdef
  set X : ℝ := N / e with hXdef
  set L := Real.log X with hLdef
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (hP h)).2
  have hrange (q : ℕ) (hq : q ∈ sieveModuli P W R) := sieveModuli_mem_Icc hW hr hp hq
  have hdiv (q : ℕ) (hq : q ∈ sieveModuli P W R) : e ∣ q := heW.trans (sieveModuli_dvd hq)
  have hq0 (q : ℕ) (hq : q ∈ sieveModuli P W R) : 0 < q / e :=
    Nat.div_pos (Nat.le_of_dvd (hrange q hq).1 (hdiv q hq)) he
  let Q := (sieveModuli P W R).image (· / e)
  have hQ : Q ⊆ Icc 1 ⌊X ^ (1 / 25 : ℝ)⌋₊ := by
    intro q' hq'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hq'
    obtain ⟨hq1, hq2⟩ := hrange q hq
    refine mem_Icc.mpr ⟨hq0 q hq, Nat.le_floor ?_⟩
    rw [Nat.cast_div (hdiv q hq) he'.ne']
    have hR4 : (q : ℝ) ≤ (R : ℝ) ^ 4 := by exact_mod_cast hq2
    have hXr : X ^ (1 / 25 : ℝ) = (R : ℝ) ^ 4 / (e : ℝ) ^ (1 / 25 : ℝ) := by
      rw [hXdef, hNdef, Real.div_rpow (by positivity) he'.le, Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity),
        show (↑(100:ℕ) : ℝ) * (1 / 25 : ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast]
    rw [hXr]
    have he1 : (e : ℝ) ^ (1 / 25 : ℝ) ≤ e := by
      calc (e : ℝ) ^ (1 / 25 : ℝ) ≤ (e : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast he) (by norm_num)
        _ = e := Real.rpow_one _
    calc (q : ℝ) / e ≤ (R : ℝ) ^ 4 / e := by gcongr
      _ ≤ (R : ℝ) ^ 4 / (e : ℝ) ^ (1 / 25 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) he1
  have hQv : ∀ q' ∈ Q, ∃ d : ℕ, Squarefree d ∧ ¬e' ∣ d ∧ q' ∣ W * d := by
    intro q' hq'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hq'
    have hq'' := hq
    simp only [sieveModuli, shortSubsets, mem_image, mem_filter, mem_powerset] at hq''
    obtain ⟨d, ⟨hdP, -⟩, hqd⟩ := hq''
    refine ⟨∏ p ∈ d, p, ?_, ?_, ?_⟩
    · have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ d, p)
      rwa [Nat.primeFactors_prod fun p h ↦ hp p (hdP h)] at hsq
    · intro hdiv'
      obtain ⟨p, hpd, hep⟩ := (Prime.dvd_finsetProd_iff he'p.prime _).mp hdiv'
      apply hne
      rw [(Nat.prime_dvd_prime_iff_eq he'p (hp p (hdP hpd))).mp hep]
      exact hdP hpd
    · rw [hqd]
      exact Nat.div_dvd_of_dvd (hdiv q hq)
  have hsum := hs Q hQ hQv
  have hinj : Set.InjOn (· / e) (sieveModuli P W R : Set ℕ) := by
    intro q₁ h₁ q₂ h₂ h12
    exact (Nat.div_left_inj (hdiv q₁ h₁) (hdiv q₂ h₂)).mp h12
  rw [sum_image hinj] at hsum
  have hterm (q : ℕ) (hq : q ∈ sieveModuli P W R) :
      (q.divisors.card : ℝ) ^ (8 * k) * primeError X (q / e) ≤
        T * (((q / e).divisors.card : ℝ) ^ (8 * k) * primeError X (q / e)) := by
    have h1 : (q.divisors.card : ℝ) ≤ e.divisors.card * (q / e).divisors.card := by
      have h2 : (e * (q / e)).divisors.card ≤ e.divisors.card * (q / e).divisors.card := by
        rw [Nat.divisors_mul]
        exact Finset.card_mul_le
      rw [Nat.mul_div_cancel' (hdiv q hq)] at h2
      exact_mod_cast h2
    rw [← mul_assoc, hT, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _)
      (zero_le_primeError _ _)
  have hS : ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * k) * primeError X (q / e) ≤
      T * (X / L ^ (12 * k + 1)) := by
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hT0
  have hS0 : 0 ≤ ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * k) *
      primeError X (q / e) :=
    sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (zero_le_primeError _ _)
  have hL : 0 < L := by
    have : 0 ≤ B * 2 ^ (12 * k) * T * W := by positivity
    linarith
  have hX0 : 0 < X := lt_of_lt_of_le he' hXe
  have hNX : N = X * e := by rw [hXdef]; field_simp
  have hlogN : Real.log N ≤ 2 * L := by
    rw [hNX, Real.log_mul hX0.ne' he'.ne']
    have := Real.log_le_log he' hXe
    linarith
  have hlogN0 : 0 ≤ Real.log N := by
    rw [hNdef]
    exact Real.log_natCast_nonneg _
  have hE6 : Real.exp (6 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ)) ≤ (2 * L) ^ (12 * k) := by
    rw [show 6 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) = ((6 * k : ℕ) : ℝ) * ∑ p ∈ P, 1 / (p : ℝ) by
      push_cast; ring, Real.exp_nat_mul]
    have hR0 : 0 < R := hW.trans_le hr
    have hfN : Real.exp (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.log N ^ 2 := by
      refine (hf P hP).trans (pow_le_pow_left₀ (Real.log_natCast_nonneg R) ?_ 2)
      rw [hNdef, Nat.cast_pow]
      exact Real.log_le_log (by exact_mod_cast hR0)
        (le_self_pow₀ (by exact_mod_cast hR0) (by norm_num))
    calc Real.exp (∑ p ∈ P, 1 / (p : ℝ)) ^ (6 * k) ≤ (Real.log N ^ 2) ^ (6 * k) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hfN _
      _ = Real.log N ^ (12 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ (2 * L) ^ (12 * k) := pow_le_pow_left₀ hlogN0 hlogN _
  have hXN : X ≤ N := by
    rw [hNX]
    exact le_mul_of_one_le_right hX0.le (by exact_mod_cast he)
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  calc B * (Real.exp (6 * (k : ℝ) * ∑ p ∈ P, 1 / (p : ℝ)) *
        ∑ q ∈ sieveModuli P W R, (q.divisors.card : ℝ) ^ (8 * k) * primeError X (q / e))
      ≤ B * ((2 * L) ^ (12 * k) * (T * (X / L ^ (12 * k + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB0
        exact mul_le_mul hE6 hS hS0 (by positivity)
    _ = B * 2 ^ (12 * k) * T * X / L := by
        rw [mul_pow, pow_succ]
        field_simp
    _ ≤ X / W := by
        rw [div_le_div_iff₀ hL hW']
        have : B * 2 ^ (12 * k) * T * W ≤ L := by linarith
        nlinarith
    _ ≤ N / W := by gcongr

/-- The weighted count of prime values of one form exceeds `m` times the threshold for the
ordinary count once the gain `c r` of the profile is large. -/
private lemma form_count_large {m : ℕ} {c r ℓ N V J w M A T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (hV : 0 < V) (hJ : 1 ≤ J) (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ)
    (hc : 20 * (3 * (m : ℝ) * 819200 + 1) < c * r) (hA : N / 20 ≤ A)
    (hM : J * c * r ^ 2 * (T / V) * ℓ ≤ M) (hw : |w - A / T * M| ≤ N / V) :
    (m : ℝ) * (819200 * r * ℓ) * (3 * (N / V) * J) < w := by
  have hJ0 : 0 < J := by linarith
  have hr0 : 0 < r := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  set u := N / V * J * r * ℓ with hu
  have hu0 : 0 < u := by positivity
  have hcr : 0 < c * r := lt_trans (by positivity) hc
  have hc0 : 0 < c := pos_of_mul_pos_left hcr hr0.le
  have h1 : u * (c * r / 20) ≤ A / T * M := by
    have hA' : N / 20 / T ≤ A / T := div_le_div_of_nonneg_right hA hT.le
    calc u * (c * r / 20) = N / 20 / T * (J * c * r ^ 2 * (T / V) * ℓ) := by
          rw [hu]
          field_simp
      _ ≤ A / T * M := mul_le_mul hA' hM (by positivity) (div_nonneg hA0.le hT.le)
  have h2 : N / V ≤ u := by
    have h3 : 1 ≤ J * r * ℓ := by
      have := mul_le_mul hJ hr zero_le_one hJ0.le
      have := mul_le_mul this hℓ zero_le_one (mul_pos hJ0 hr0).le
      linarith
    calc N / V = N / V * 1 := (mul_one _).symm
      _ ≤ N / V * (J * r * ℓ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = u := by rw [hu]; ring
  have h4 : u * (20 * (3 * (m : ℝ) * 819200 + 1)) < u * (c * r) := mul_lt_mul_of_pos_left hc hu0
  have h5 := (abs_le.mp hw).1
  have h6 : (m : ℝ) * (819200 * r * ℓ) * (3 * (N / V) * J) = u * (3 * m * 819200) := by
    rw [hu]
    ring
  rw [h6]
  nlinarith

private lemma totient_eq_mul {e W : ℕ} (he : 0 < e) (h : e * e ∣ W) :
    W.totient = e * (W / e).totient := by
  have hd : e ∣ W / e := by
    obtain ⟨t, rfl⟩ := h
    rw [mul_assoc, Nat.mul_div_cancel_left _ he]
    exact dvd_mul_right _ _
  have key := Nat.totient_gcd_mul_totient_mul e (W / e)
  rw [Nat.gcd_eq_left hd, Nat.mul_div_cancel' ((dvd_mul_right e e).trans h)] at key
  have hpos : 0 < e.totient := Nat.totient_pos.mpr he
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [key]; ring)

private lemma detect_prime_forms {k W N m : ℕ} (h e : Fin k → ℕ) (he : ∀ i, 0 < e i)
    (a : ZMod W) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∀ i, e i ≤ N) (L : ℕ)
    (hl : ∀ i, 4 * (L + h i) ≤ N)
    (hgt : m * Real.log N * classSum N a w <
      ∑ i, classSum N a (fun x ↦ formWeight N (e i) (h i) x * w x)) :
    ∃ x : ℕ, L < x ∧ a = (x : ZMod W) ∧
      m < #{i | e i ∣ x + h i ∧ ((x + h i) / e i).Prime} := by
  unfold classSum at hgt
  rw [mul_sum, sum_comm] at hgt
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt hgt
  by_cases ha : a = (x : ZMod W)
  swap
  · simp [ha] at hx
  simp only [ha, ↓reduceIte, ← sum_mul] at hx
  have hb (i : Fin k) : 0 ≤ formWeight N (e i) (h i) x ∧
      formWeight N (e i) (h i) x ≤ Real.log N := by
    unfold formWeight
    split_ifs
    · have he1 : (1 : ℝ) ≤ e i := by exact_mod_cast he i
      have hX : 1 ≤ (N : ℝ) / e i := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact_mod_cast hn i
      obtain ⟨h1, h2⟩ := primeWeight_bounds hX ((x + h i) / e i)
      exact ⟨h1, h2.trans (Real.log_le_log (by linarith) (div_le_self (by positivity) he1))⟩
    · exact ⟨le_rfl, Real.log_natCast_nonneg N⟩
  have hs (i : Fin k) (h' : formWeight N (e i) (h i) x ≠ 0) :
      e i ∣ x + h i ∧ ((x + h i) / e i).Prime ∧ L < x := by
    unfold formWeight at h'
    split_ifs at h' with hd
    · have he' : (0 : ℝ) < e i := by exact_mod_cast he i
      have hN : (0 : ℝ) < N := lt_of_lt_of_le he' (by exact_mod_cast hn i)
      obtain ⟨hp, hl', _⟩ := primeWeight_support (by positivity) h'
      refine ⟨hd, hp, ?_⟩
      rw [Nat.cast_div hd he'.ne', div_div, div_lt_div_iff₀ (by positivity) he'] at hl'
      have h4 : (N : ℝ) < 4 * ((x + h i : ℕ) : ℝ) := by nlinarith
      have h4' : N < 4 * (x + h i) := by exact_mod_cast h4
      have := hl i
      omega
    · exact absurd rfl h'
  have hp0 : 0 ≤ (m : ℝ) * Real.log N := by
    have := Real.log_natCast_nonneg N
    positivity
  have hpos : 0 < ∑ i, formWeight N (e i) (h i) x := by
    by_contra! h'
    exact hx.not_ge (mul_le_mul_of_nonneg_right (h'.trans hp0) (hw x))
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine ⟨x, (hs i hi).2.2, ha, ?_⟩
  by_contra! hs'
  apply hx.not_ge
  refine mul_le_mul_of_nonneg_right ?_ (hw x)
  calc
    _ ≤ ∑ i, if e i ∣ x + h i ∧ ((x + h i) / e i).Prime then Real.log N else 0 := by
      refine sum_le_sum fun i _ ↦ ?_
      by_cases h' : formWeight N (e i) (h i) x = 0
      · rw [h']
        split
        · exact Real.log_natCast_nonneg N
        · exact le_rfl
      · obtain ⟨hd, hp, _⟩ := hs i h'
        rw [ite_eq_left ⟨hd, hp⟩]
        exact (hb i).2
    _ ≤ _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; gcongr

/-- A Maynard–Tao theorem for the linear forms `(x + h i) / e i`. For every `m` there are `k ≥ 4`
and `D` with the following property. Take `k` distinct shifts `h i`, positive `e i`
and `W > 0` divisible by every `e i ^ 2` and by every prime up to the maximum of `D`, `k` and the
largest shift. In every class `a` modulo `W` satisfying `FormOK (e i) (h i) W a` for all `i`,
there are arbitrarily large `x` for which more than `m` of the `(x + h i) / e i` are integers
and prime. -/
private theorem forms_presieved (m : ℕ) :
    ∃ k D : ℕ, 4 ≤ k ∧ ∀ h : Fin k → ℕ, Function.Injective h →
      ∀ e : Fin k → ℕ, (∀ i, 0 < e i) → ∀ W : ℕ, 0 < W →
      (∀ p : ℕ, p.Prime → p ≤ max D (max k (univ.sup h)) → p ∣ W) → (∀ i, e i * e i ∣ W) →
      ∀ a : ZMod W, (∀ i, FormOK (e i) (h i) W a) → ∀ L : ℕ,
        ∃ x : ℕ, L < x ∧ a = (x : ZMod W) ∧
          m < #{i | e i ∣ x + h i ∧ ((x + h i) / e i).Prime} := by
  obtain ⟨c,hc,hgain⟩ := profile_gain_set
  obtain ⟨r,hr⟩ := exists_nat_gt (max 2 (20 * (3 * (m : ℝ) * 819200 + 1) / c))
  have hr2 : (2 : ℝ) < r := lt_of_le_of_lt (le_max_left ..) hr
  replace hr := lt_of_le_of_lt (le_max_right ..) hr
  have hr0 : 0 < r := by exact_mod_cast (lt_trans (by positivity) hr : (0 : ℝ) < r)
  have hr2' : 2 ≤ r := by exact_mod_cast hr2.le
  rw [div_lt_iff₀ hc,mul_comm (r : ℝ)] at hr
  obtain ⟨D,hD⟩ := hgain r hr0
  have hk4 : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr2'
  refine ⟨2 ^ r, D, hk4, fun h hi e he W hW hw he2 a hu L ↦ ?_⟩
  have heW (i : Fin (2 ^ r)) : e i ∣ W := (dvd_mul_right (e i) (e i)).trans (he2 i)
  have ht : Tendsto (sieveRadius r) atTop atTop :=
    tendsto_pow_atTop (by positivity : (8192 * 2 ^ r * r : ℕ) ≠ 0)
  have ht' := (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp ht
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := hD W hW (fun p hp hle ↦ hw p hp (hle.trans (le_max_left ..)))
  have hfd := Filter.eventually_all.2 fun i : Fin (2 ^ r) ↦
    form_discrepancy (2 ^ r) r W (e i) (2 * 2 ^ r) hW (he i) (heW i)
  suffices ∀ᶠ Y : ℕ in atTop, ∃ x : ℕ, L < x ∧ a = (x : ZMod W) ∧
      m < #{i | e i ∣ x + h i ∧ ((x + h i) / e i).Prime} from this.exists.choose_spec
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop 1,
    ht'.eventually_ge_atTop (200000 * W), ht'.eventually_ge_atTop (4 * (L + univ.sup h)),
    ht.eventually_ge_atTop W, ht.eventually_ge_atTop 4,
    hg, ht.eventually (cluster_counts r hW h a), ht.eventually hfd]
    with Y hy hl hN hlarge hRW hR4 hmodel hsd hfd'
  let R := sieveRadius r Y
  let N := R ^ 100
  change 200000 * W ≤ N at hN
  change 4 * (L + univ.sup h) ≤ N at hlarge
  change W ≤ R at hRW
  change 4 ≤ R at hR4
  change 1 ≤ Real.log (Y : ℝ) at hl
  have hn : 0 < N := by
    have : 0 < 200000 * W := by positivity
    omega
  have hL (i : Fin (2 ^ r)) : 4 * (L + h i) ≤ N :=
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (le_sup (f := h) (mem_univ i)) L)).trans hlarge
  have hu4 (i : Fin (2 ^ r)) : 4 * h i ≤ N := by
    have := hL i
    omega
  have heN (i : Fin (2 ^ r)) : e i ≤ N := by
    have : e i ≤ W := Nat.le_of_dvd hW (heW i)
    have : W ≤ 200000 * W := Nat.le_mul_of_pos_left W (by norm_num)
    omega
  obtain ⟨e0, he0, he0W, hsd⟩ := hsd
  choose e' he'p he'big hfb using hfd'
  let E : Finset ℕ := insert e0 (univ.image e')
  have hE : ∑ x ∈ E, 1 / (x : ℝ) ≤ 1 := by
    have h1 : ∑ x ∈ E, 1 / (x : ℝ) ≤ 1 / (e0 : ℝ) + ∑ x ∈ univ.image e', 1 / (x : ℝ) := by
      by_cases hm : e0 ∈ univ.image e'
      · rw [show E = univ.image e' from insert_eq_of_mem hm]
        have : (0 : ℝ) ≤ 1 / (e0 : ℝ) := by positivity
        linarith
      · rw [show E = insert e0 (univ.image e') from rfl, sum_insert hm]
    have h2 : 1 / (e0 : ℝ) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ e0 := by exact_mod_cast (show 2 ≤ e0 by omega)
      exact one_div_le_one_div_of_le (by norm_num) this
    have h3 : ∑ x ∈ univ.image e', 1 / (x : ℝ) ≤ (univ.image e').card • (1 / (2 * 2 ^ r : ℝ)) := by
      refine sum_le_card_nsmul _ _ _ fun x hx ↦ ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      have : (2 * 2 ^ r : ℝ) ≤ e' i := by
        have := (le_max_right W (2 * 2 ^ r)).trans (he'big i).le
        exact_mod_cast this
      exact one_div_le_one_div_of_le (by positivity) this
    have h4 : ((univ.image e').card • (1 / (2 * 2 ^ r : ℝ))) ≤ 1 / 2 := by
      rw [nsmul_eq_mul]
      have hc : ((univ.image e').card : ℝ) ≤ 2 ^ r := by
        have := card_image_le (s := (univ : Finset (Fin (2 ^ r)))) (f := e')
        rw [card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      calc ((univ.image e').card : ℝ) * (1 / (2 * 2 ^ r)) ≤ 2 ^ r * (1 / (2 * 2 ^ r)) := by
            gcongr
        _ = 1 / 2 := by field_simp
    linarith
  let P := sievePrimesSet W E (Y ^ (2 ^ r))
  have hP : P ⊆ R.primesLE := fun _ hp ↦
    Nat.primesLE_mono (le_sieveRadius hr0 hy) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have hnE (x : ℕ) (hx : x ∈ E) : x ∉ P := fun hP' ↦ (Finset.mem_sdiff.mp hP').2 hx
  obtain ⟨J,hj,hm,hm'⟩ := hmodel E hE
  have hpr (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (hP hp)).2
  have hbig (p : ℕ) (hp : p ∈ P) : ¬ p ∣ W ∧ max D (max (2 ^ r) (univ.sup h)) < p := by
    have h2 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2
    have hn' : ¬p ∣ W := fun hd ↦ h2 (Nat.mem_primeFactors.mpr ⟨hpr p hp, hd, hW.ne'⟩)
    exact ⟨hn', lt_of_not_ge fun hl' ↦ hn' (hw p (hpr p hp) hl')⟩
  have hinj (p : ℕ) (hp : p ∈ P) : Function.Injective (fun i ↦ (h i : ZMod p)) := by
    have ht' := (hbig p hp).2
    have hb (i) : h i < p :=
      (le_sup (mem_univ i)).trans_lt (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht')
    intro i j he'
    exact hi (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff ..).mp he') (hb i) (hb j))
  have hcond (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ W.Coprime p ∧
      Fintype.card (Fin (2 ^ r)) ≤ p ∧ Function.Injective (fun i ↦ (h i : ZMod p)) := by
    refine ⟨hpr p hp, ((hpr p hp).coprime_iff_not_dvd.mpr (hbig p hp).1).symm, ?_, hinj p hp⟩
    rw [Fintype.card_fin]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hbig p hp).2.le
  have hq (q : ℕ) (h' : q ∈ sieveModuli P W R) := sieveModuli_mem_Icc hW hRW hpr h'
  have hcc := hsd P hP (hnE e0 (mem_insert_self _ _))
    (fun p hp ↦ ⟨(hcond p hp).2.1, by simpa using (hcond p hp).2.2.1, (hcond p hp).2.2.2⟩) Y
  have hord : |classSum N a (clusterWeight P R Y r h) -
      (N : ℝ) / W * profileMoment P R Y r (∅ : Finset (Fin (2 ^ r)))| ≤ (N : ℝ) / W := hcc.1
  have hlen : 4 * R ^ 4 ≤ R ^ 100 :=
    calc 4 * R ^ 4 ≤ R ^ 96 * R ^ 4 :=
          Nat.mul_le_mul_right _ (hR4.trans (Nat.le_self_pow (by norm_num) R))
      _ = R ^ 100 := by ring
  have hform (i : Fin (2 ^ r)) :
      |classSum N a (fun x ↦ formWeight N (e i) (h i) x * clusterWeight P R Y r h x) -
        e i * triangleMass ((N : ℝ) / e i) / (W.totient : ℝ) * profileMoment P R Y r {i}| ≤
        (N : ℝ) / W := by
    have hP' (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ (e i).Coprime p ∧
        Function.Injective (fun i ↦ (h i : ZMod p)) :=
      ⟨hpr p hp, Nat.Coprime.coprime_dvd_left (heW i)
        ((hpr p hp).coprime_iff_not_dvd.mpr (hbig p hp).1).symm, hinj p hp⟩
    have hdq (q : ℕ) (h' : q ∈ sieveModuli P W R) : e i ∣ q := (heW i).trans (sieveModuli_dvd h')
    have h4q (q : ℕ) (h' : q ∈ sieveModuli P W R) : 4 * q ≤ N :=
      (Nat.mul_le_mul_left 4 (hq q h').2).trans hlen
    have ho := clusterWeight_transfer (R := R) h Y r N (formWeight N (e i) (h i))
      (formMain (triangleMass ((N : ℝ) / e i)) (e i) (h i))
      (fun q ↦ primeError ((N : ℝ) / e i) (q / e i)) hW a hcond
      (respectsSlots_form P h _ (he i) i hP')
      (fun q h' b ↦ form_error hn (he i) (hdq q h') (hq q h').1 (hu4 i) (h4q q h') b)
    simp only [Fintype.card_fin] at ho
    rw [formMain, ite_eq_left (hu i)] at ho
    have hb := ho.trans (hfb i P hP (hnE _ (mem_insert_of_mem (mem_image_of_mem e' (mem_univ i)))))
    rwa [totient_eq_mul (he i) (he2 i), Nat.cast_mul,
      mul_div_mul_left _ _ (by exact_mod_cast (he i).ne' : (e i : ℝ) ≠ 0)]
  have ha (i : Fin (2 ^ r)) : (N : ℝ) / 20 ≤ e i * triangleMass ((N : ℝ) / e i) := by
    have he' : (0 : ℝ) < e i := by exact_mod_cast he i
    have h1 : (200000 : ℝ) ≤ (N : ℝ) / e i := by
      rw [le_div_iff₀ he']
      have : (200000 * W : ℝ) ≤ N := by exact_mod_cast hN
      have : (e i : ℝ) ≤ W := by exact_mod_cast Nat.le_of_dvd hW (heW i)
      nlinarith
    have h2 := triangle_mass h1
    have h3 : (N : ℝ) / e i / 20 ≤ triangleMass ((N : ℝ) / e i) := h2
    calc (N : ℝ) / 20 = e i * ((N : ℝ) / e i / 20) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 he'.le
  have hgt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (2 ^ r))) fun i _ ↦
    form_count_large (by positivity : (0 : ℝ) < N)
      (by exact_mod_cast Nat.totient_pos.mpr hW : (0 : ℝ) < W.totient)
      (by positivity) hj (by exact_mod_cast hr0 : (1 : ℝ) ≤ r) hl hr (ha i) (hm' i) (hform i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hgt
  have hscale : Real.log (N : ℝ) = (2 : ℝ) ^ r * (819200 * (r : ℝ) * Real.log Y) := by
    unfold N R sieveRadius
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  refine detect_prime_forms h e he a _ (clusterWeight_nonneg P R Y r h) heN L hL ?_
  have h0 := Real.log_natCast_nonneg N
  have hcs : classSum N a (clusterWeight P R Y r h) ≤ 3 * ((N : ℝ) / W) * J := by
    have h1 := (abs_le.mp hord).2
    have h2 : (N : ℝ) / W * profileMoment P R Y r (∅ : Finset (Fin (2 ^ r))) ≤
        (N : ℝ) / W * (2 * J) := mul_le_mul_of_nonneg_left hm (by positivity)
    have h3 : (N : ℝ) / W ≤ (N : ℝ) / W * J := le_mul_of_one_le_right (by positivity) hj
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcs (by positivity)) (lt_of_eq_of_lt ?_ hgt)
  rw [hscale]
  ring

end MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

/-!
## Two prime cofactors give consecutive integers with equal divisor counts
-/

namespace MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

open Finset

/-- `forms_presieved` with the class given by a natural number representative. -/
private theorem forms_presieved_nat (m : ℕ) :
    ∃ k D : ℕ, 4 ≤ k ∧ ∀ h : Fin k → ℕ, Function.Injective h →
      ∀ e : Fin k → ℕ, (∀ i, 0 < e i) → ∀ W : ℕ, 0 < W →
      (∀ p : ℕ, p.Prime → p ≤ max D (max k (univ.sup h)) → p ∣ W) → (∀ i, e i * e i ∣ W) →
      ∀ b : ℕ, (∀ i, e i ∣ b + h i ∧ ((b + h i) / e i).Coprime W) → ∀ L : ℕ,
        ∃ x : ℕ, L < x ∧ x ≡ b [MOD W] ∧
          m < #{i | e i ∣ x + h i ∧ ((x + h i) / e i).Prime} := by
  obtain ⟨k, D, hk, H⟩ := forms_presieved m
  refine ⟨k, D, hk, fun h hi e he W hW hw he2 b hb L ↦ ?_⟩
  have : NeZero W := ⟨hW.ne'⟩
  have hok (i : Fin k) : FormOK (e i) (h i) W (b : ZMod W) := by
    have heW : e i ∣ W := (dvd_mul_right (e i) (e i)).trans (he2 i)
    have hval : ((b : ZMod W) + (h i : ZMod W)).val = (b + h i) % W := by
      rw [← Nat.cast_add, ZMod.val_natCast]
    rw [FormOK, hval]
    have hmod : (b + h i) % W ≡ b + h i [MOD W] := Nat.mod_modEq _ _
    have hd : e i ∣ (b + h i) % W := (hmod.dvd_iff heW).mpr (hb i).1
    refine ⟨heW, hd, ?_⟩
    have h2 := modEq_div hmod hd (hb i).1 heW (he i)
    unfold Nat.Coprime
    rw [h2.gcd_eq]
    exact Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd heW) (hb i).2
  obtain ⟨x, hx, hax, hc⟩ := H h hi e he W hW hw he2 (b : ZMod W) hok L
  exact ⟨x, hx, ((ZMod.natCast_eq_natCast_iff _ _ _).mp hax).symm, hc⟩

/-- For nonzero `y, g` with `g ∣ y`, `v_p(g)` is the smaller of `v_p(y)` and `v_p(y + g)`. -/
private lemma val_gap {p y g : ℕ} (hp : p.Prime) (hy : y ≠ 0) (hg : g ≠ 0) (hd : g ∣ y) :
    g.factorization p = min (y.factorization p) ((y + g).factorization p) := by
  have hyg : y + g ≠ 0 := by omega
  have h1 : g.factorization p ≤ y.factorization p :=
    (Nat.factorization_le_iff_dvd hg hy).mpr hd p
  have h2 : g.factorization p ≤ (y + g).factorization p :=
    (Nat.factorization_le_iff_dvd hg hyg).mpr (dvd_add hd dvd_rfl) p
  refine le_antisymm (le_min h1 h2) ((hp.pow_dvd_iff_le_factorization hg).mp ?_)
  have a1 : p ^ min (y.factorization p) ((y + g).factorization p) ∣ y :=
    (pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd y p)
  have a2 : p ^ min (y.factorization p) ((y + g).factorization p) ∣ y + g :=
    (pow_dvd_pow p (min_le_right _ _)).trans (Nat.ordProj_dvd (y + g) p)
  exact (Nat.dvd_add_right a1).mp a2

/-- If the prime factors of `n ≠ 0` lie in `insert π P` for a prime `π ∉ P` dividing `n` exactly
once, then `τ(n)` is twice the product of `v_p(n) + 1` over `p ∈ P`. -/
private lemma card_divisors_eq_two_mul {n π : ℕ} {P : Finset ℕ} (hn : n ≠ 0) (hπP : π ∉ P)
    (hπ : n.factorization π = 1) (hsub : n.primeFactors ⊆ insert π P) :
    n.divisors.card = 2 * ∏ p ∈ P, (n.factorization p + 1) := by
  rw [Nat.card_divisors hn, prod_subset hsub fun p _ hp ↦ by
    rw [(Nat.factorization_eq_zero_iff _ _).mpr (by rw [Nat.mem_primeFactors] at hp; tauto),
      zero_add], prod_insert hπP, hπ]

/-- Let `y = e π` with `π > B` prime and all prime factors of `e` at most `B`, and let
`0 < g ≤ B` divide `y`. Then `τ(y / g)` is twice the product over the primes `p ≤ B` of
`v_p(y) - v_p(g) + 1`. -/
private lemma card_divisors_div {B y e π g : ℕ} (he : e ≠ 0) (hπ : π.Prime) (hπB : B < π)
    (hy : y = e * π) (heB : ∀ q, q.Prime → q ∣ e → q ≤ B) (hg : 0 < g) (hgB : g ≤ B)
    (hgy : g ∣ y) :
    (y / g).divisors.card =
      2 * ∏ p ∈ Nat.primesLE B, (y.factorization p - g.factorization p + 1) := by
  have hN : y / g * g = y := Nat.div_mul_cancel hgy
  have hy0 : y ≠ 0 := by rw [hy]; exact mul_ne_zero he hπ.ne_zero
  have hN0 : y / g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact hy0 hN.symm
  have hfac (p : ℕ) : (y / g).factorization p = y.factorization p - g.factorization p := by
    have h1 := congrArg (fun n ↦ n.factorization p) hN
    rw [Nat.factorization_mul hN0 hg.ne', Finsupp.add_apply] at h1
    omega
  have hπP : π ∉ Nat.primesLE B := fun h' ↦ by have := (Nat.mem_primesLE.mp h').1; omega
  have hπe : ¬ π ∣ e := fun h' ↦ by have := heB π hπ h'; omega
  have hπg : ¬ π ∣ g := fun h' ↦ by have := Nat.le_of_dvd hg h'; omega
  have hNπ : (y / g).factorization π = 1 := by
    rw [hfac, hy, Nat.factorization_mul he hπ.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hπe, hπ.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hπg]
    norm_num
  have hsub : (y / g).primeFactors ⊆ insert π (Nat.primesLE B) := by
    intro q hq
    obtain ⟨hqp, hqN, -⟩ := Nat.mem_primeFactors.mp hq
    have hqy : q ∣ e * π := hy ▸ hqN.trans ⟨g, hN.symm⟩
    rcases (Nat.Prime.dvd_mul hqp).mp hqy with h1 | h1
    · exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨heB q hqp h1, hqp⟩)
    · rw [(Nat.prime_dvd_prime_iff_eq hqp hπ).mp h1]
      exact mem_insert_self _ _
  rw [card_divisors_eq_two_mul hN0 hπP hNπ hsub]
  exact congrArg _ (prod_congr rfl fun p _ ↦ by rw [hfac])

/-- For every `L` there is `n > L` with `τ(n) = τ(n + 1)`. -/
private theorem exists_gt_equal_divisor_counts (L : ℕ) :
    ∃ n : ℕ, L < n ∧ n.divisors.card = (n + 1).divisors.card := by
  classical
  obtain ⟨k, D, hk4, H⟩ := forms_presieved_nat 1
  obtain ⟨h, hmono, b, B, hb0, hDB, hkB, hhB, hdiv, hprod⟩ := local_data k D (by omega)
  set E := b + B + 1 with hE
  set M := ∏ p ∈ Nat.primesLE B, p ^ E with hM
  have hM0 : 0 < M := prod_pos fun p hp ↦ pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  have hpM (p : ℕ) (hp : p ∈ Nat.primesLE B) : p ^ E ∣ M := dvd_prod_of_mem (fun p ↦ p ^ E) hp
  have hMB (q : ℕ) (hq : q.Prime) (hqM : q ∣ M) : q ≤ B := by
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqM
    rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.mem_primesLE.mp hp).2).mp (hq.dvd_of_dvd_pow hqp)]
    exact (Nat.mem_primesLE.mp hp).1
  have hVE (i : ℕ) (hi : i < k) (p : ℕ) : (b + h i).factorization p < E := by
    have := Nat.factorization_lt p (show b + h i ≠ 0 by omega)
    have := hhB i hi
    omega
  let hF : Fin k → ℕ := fun i ↦ h i.val
  have hFmono : StrictMono hF := fun i j hij ↦ hmono i j hij j.isLt
  let e : Fin k → ℕ := fun i ↦ Nat.gcd (b + hF i) M
  have he0 (i : Fin k) : 0 < e i := Nat.gcd_pos_of_pos_right _ hM0
  have heM (i : Fin k) : e i ∣ M := Nat.gcd_dvd_right _ _
  have he2 (i : Fin k) : e i * e i ∣ M * M := mul_dvd_mul (heM i) (heM i)
  have hwB (p : ℕ) (hp : p.Prime) (hle : p ≤ max D (max k (univ.sup hF))) : p ∣ M * M := by
    have hpB : p ≤ B :=
      hle.trans (max_le hDB (max_le hkB (Finset.sup_le fun i _ ↦ hhB i i.isLt)))
    exact (dvd_pow_self p (by omega)).trans
      ((hpM p (Nat.mem_primesLE.mpr ⟨hpB, hp⟩)).trans (dvd_mul_right M M))
  have hcopM (i : Fin k) : ((b + hF i) / e i).Coprime M := by
    refine Nat.Coprime.prod_right fun p hp ↦ Nat.Coprime.pow_right _ ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    rw [Nat.coprime_comm, hpr.coprime_iff_not_dvd]
    intro hpd
    have hne : b + hF i ≠ 0 := by omega
    have h1 : p ^ (b + hF i).factorization p ∣ e i := Nat.dvd_gcd (Nat.ordProj_dvd _ p)
      ((pow_dvd_pow p (hVE i i.isLt p).le).trans (hpM p hp))
    have h2 : p ^ ((b + hF i).factorization p + 1) ∣ b + hF i := by
      have hmul : e i * ((b + hF i) / e i) = b + hF i :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      rw [pow_succ]
      exact (mul_dvd_mul h1 hpd).trans (dvd_of_eq hmul)
    exact Nat.pow_succ_factorization_not_dvd hne hpr h2
  have hcop (i : Fin k) : e i ∣ b + hF i ∧ ((b + hF i) / e i).Coprime (M * M) :=
    ⟨Nat.gcd_dvd_left _ _, (hcopM i).mul_right (hcopM i)⟩
  obtain ⟨x, hxL, hxb, hcount⟩ := H hF hFmono.injective e he0 (M * M) (Nat.mul_pos hM0 hM0) hwB
    he2 b hcop (M * B * (L + B + 1))
  have hxE (i p : ℕ) (hp : p ∈ Nat.primesLE B) : x + h i ≡ b + h i [MOD p ^ E] :=
    (hxb.of_dvd ((hpM p hp).trans (dvd_mul_right M M))).add_right _
  have hbig (m : Fin k) (hm : e m ∣ x + hF m) : B < (x + hF m) / e m := by
    by_contra hle
    push Not at hle
    have h1 : (x + hF m) / e m * e m = x + hF m := Nat.div_mul_cancel hm
    have h2 : (x + hF m) / e m * e m ≤ B * M := Nat.mul_le_mul hle (Nat.le_of_dvd hM0 (heM m))
    have h3 : B * M ≤ M * B * (L + B + 1) :=
      calc B * M = M * B * 1 := by ring
        _ ≤ M * B * (L + B + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have heB (m : Fin k) (q : ℕ) (hq : q.Prime) (hqe : q ∣ e m) : q ≤ B :=
    hMB q hq (hqe.trans (heM m))
  have key (s t : Fin k) (hst : s < t)
      (hs : s ∈ ({i | e i ∣ x + hF i ∧ ((x + hF i) / e i).Prime} : Finset (Fin k)))
      (ht : t ∈ ({i | e i ∣ x + hF i ∧ ((x + hF i) / e i).Prime} : Finset (Fin k))) :
      ∃ n : ℕ, L < n ∧ n.divisors.card = (n + 1).divisors.card := by
    obtain ⟨hes, hps⟩ := (mem_filter.mp hs).2
    obtain ⟨het, hpt⟩ := (mem_filter.mp ht).2
    have hij : s.val < t.val := hst
    have hjk : t.val < k := t.isLt
    have hlt := hmono s.val t.val hij hjk
    set g := h t.val - h s.val with hg
    have hg0 : 0 < g := by omega
    have hgB : g ≤ B := (Nat.sub_le _ _).trans (hhB t.val hjk)
    have hgy : g ∣ b + h s.val := hdiv s.val t.val hij hjk
    have hgM : g ∣ M := by
      refine (Nat.factorization_prime_le_iff_dvd hg0.ne' hM0.ne').mp fun q hq ↦ ?_
      by_cases hqg : q ∣ g
      · have hqP : q ∈ Nat.primesLE B :=
          Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hg0 hqg).trans hgB, hq⟩
        have h1 : g.factorization q ≤ (b + h s.val).factorization q :=
          (Nat.factorization_le_iff_dvd hg0.ne' (by omega)).mpr hgy q
        have h2 : E ≤ M.factorization q :=
          (hq.pow_dvd_iff_le_factorization hM0.ne').mp (hpM q hqP)
        have h3 := hVE s.val (by omega) q
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hqg]
        exact Nat.zero_le _
    have hgxs : g ∣ x + h s.val := (Nat.dvd_gcd hgy hgM).trans hes
    have hxj : x + h t.val = x + h s.val + g := by omega
    have hgxt : g ∣ x + h t.val := by rw [hxj]; exact dvd_add hgxs dvd_rfl
    refine ⟨(x + h s.val) / g, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      have h1 : (x + h s.val) / g * g = x + h s.val := Nat.div_mul_cancel hgxs
      have h2 : (x + h s.val) / g * g ≤ L * B := Nat.mul_le_mul hle hgB
      have h3 : L * B ≤ M * B * (L + B + 1) :=
        calc L * B ≤ (M * (L + B + 1)) * B :=
              Nat.mul_le_mul_right _ ((Nat.le_add_right L (B + 1)).trans
                (Nat.le_mul_of_pos_left _ hM0))
          _ = M * B * (L + B + 1) := by ring
      omega
    have hN1 : (x + h s.val) / g + 1 = (x + h t.val) / g := by
      rw [hxj, Nat.add_div_right _ hg0]
    have hτs := card_divisors_div (he0 s).ne' hps (hbig s hes)
      (Nat.mul_div_cancel' hes).symm (heB s) hg0 hgB hgxs
    have hτt := card_divisors_div (he0 t).ne' hpt (hbig t het)
      (Nat.mul_div_cancel' het).symm (heB t) hg0 hgB hgxt
    rw [hN1, hτs, hτt]
    congr 1
    have hgap (p : ℕ) (hp : p.Prime) : g.factorization p =
        min ((b + h s.val).factorization p) ((b + h t.val).factorization p) := by
      rw [val_gap hp (by omega) hg0.ne' hgy, show b + h s.val + g = b + h t.val by omega]
    calc ∏ p ∈ Nat.primesLE B, ((x + h s.val).factorization p - g.factorization p + 1)
        = ∏ p ∈ Nat.primesLE B,
            ((b + h s.val).factorization p - (b + h t.val).factorization p + 1) := by
          refine prod_congr rfl fun p hp ↦ ?_
          have hpr := (Nat.mem_primesLE.mp hp).2
          rw [val_of_modEq hpr (by omega) (hVE s.val (by omega) p) (hxE s.val p hp), hgap p hpr]
          omega
      _ = ∏ p ∈ Nat.primesLE B,
            ((b + h t.val).factorization p - (b + h s.val).factorization p + 1) :=
          hprod s.val t.val hij hjk
      _ = ∏ p ∈ Nat.primesLE B, ((x + h t.val).factorization p - g.factorization p + 1) := by
          refine prod_congr rfl fun p hp ↦ ?_
          have hpr := (Nat.mem_primesLE.mp hp).2
          rw [val_of_modEq hpr (by omega) (hVE t.val hjk p) (hxE t.val p hp), hgap p hpr]
          omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hcount
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hi hj
  · exact key j i hlt hj hi

end MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

@[expose] public section

namespace MathlibExt.NumberTheory.EqualConsecutiveDivisorCountsErdosProblem946Wanted

open MathlibExt.NumberTheory.EqualConsecutiveDivisorCounts

/-- Erdős Problem 946: there are infinitely many `n` with `τ(n) = τ(n + 1)`, where `τ(n)` is the
number of divisors of `n`. -/
def infinitelyManyEqualConsecutiveDivisorCounts : Prop :=
  {n : ℕ | n.divisors.card = (n + 1).divisors.card}.Infinite

/--
Resolved true: Heath-Brown proved that there are infinitely many `n` with `τ(n) = τ(n + 1)`;
erdosproblems.com/946 lists the problem as proved. His lower bound `≫ x / (log x)⁷` for the number
of such `n ≤ x`, improved to `≫ x / (log log x)³` by Hildebrand, is stronger than this statement and
is not proved here. Source: T. F. Bloom, Erdős Problems, Problem #946,
https://www.erdosproblems.com/946 (status PROVED); resolution: D. R. Heath-Brown, The divisor
function at consecutive integers, Mathematika (1984), 141-149, erdosproblems.com/946: Heath-Brown
proved the claim, with ≫ x/(log x)⁷ such n ≤ x (improved to ≫ x/(log log x)³ by Hildebrand),
https://www.erdosproblems.com/946.
-/
public theorem infinitelyManyEqualConsecutiveDivisorCounts_holds :
    infinitelyManyEqualConsecutiveDivisorCounts :=
  Set.infinite_of_forall_exists_gt fun L ↦ by
    obtain ⟨n, hn, h⟩ := exists_gt_equal_divisor_counts L
    exact ⟨n, h, hn⟩

end MathlibExt.NumberTheory.EqualConsecutiveDivisorCountsErdosProblem946Wanted

end
