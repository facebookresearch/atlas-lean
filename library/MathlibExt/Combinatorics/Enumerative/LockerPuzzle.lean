/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic

/-!
# The locker puzzle: following the numbers, all prisoners succeed more than 3 times in 10

The numbers $1, \dots, 2n$ of $2n$ prisoners are put in $2n$ boxes, one number per box, in a
uniformly random order. Each prisoner opens at most $n$ of the $2n$ boxes, alone, and must find his
own number; all prisoners go free only if every one of them succeeds. Each prisoner starts with the
box of his own number and then opens the box of the number he has just found. A prisoner then finds
his number exactly when the cycle of the order through his box has length at most $n$, so all
prisoners succeed when no cycle is longer than $n$. For $N/2 < k \le N$, exactly $N!/k$ of the
orders of $N$ items have a cycle of length $k$, and the prisoners succeed for the share
$1 - \sum_{n < k \le 2n} 1/k$ of the orders, more than $1 - \log 2 > 0.3$ for every $n \ge 1$
(tests).

* `exists_pow_succ_apply_eq_iff`: for every order of the numbers and every prisoner, following the
  numbers finds his number within $n$ openings exactly when the cycle through his box has length at
  most $n$.
* `card_exists_minimalPeriod_eq_mul`: for $N/2 < k \le N$, exactly $N!/k$ of the $N!$ orders of $N$
  items have a cycle of length $k$.
* `card_forall_minimalPeriod_le`: for every $n$, for a uniformly random order of the numbers in the
  boxes, all $2n$ prisoners succeed with probability $1 - \sum_{n < k \le 2n} 1/k$, and for
  $n \ge 1$ this exceeds $1 - \log 2$.

**Reading.** For $2$ prisoners the probability is $1/2$, for $4$ prisoners $5/12$, and for $100$
prisoners it lies between $0.311$ and $0.312$ (tests).

## References

* A. Gál and P. B. Miltersen, *The cell probe complexity of succinct data structures*, ICALP 2003.
* E. Curtin and M. Warshauer, *The locker puzzle*, The Mathematical Intelligencer 28 (2006).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.LockerPuzzle

open Equiv Finset

variable {N : ℕ}

-- Every point of a permutation of a finite type is periodic.
private lemma minimalPeriod_pos (σ : Perm (Fin N)) (p : Fin N) :
    0 < Function.minimalPeriod σ p := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  change Function.IsFixedPt (⇑σ)^[orderOf σ] p
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- **Following the numbers, a prisoner finds his number within $n$ openings exactly when the cycle
through his box has length at most $n$.** Let box $b$ hold the number $\sigma(b)$ for a permutation
$\sigma$ of $N$ items, and let prisoner $p$ open the boxes $p, \sigma(p), \sigma^2(p), \dots$ in
turn. His $(k + 1)$-th opening shows the number $\sigma^{k+1}(p)$. Then for every $n$, some opening
among the first $n$ shows $p$ exactly when the least $m \ge 1$ with $\sigma^m(p) = p$, the length of
the cycle of $\sigma$ through $p$, is at most $n$.

Source: in substance, E. Curtin and M. Warshauer, *The locker puzzle*, The Mathematical
Intelligencer 28 (2006). Derived here: the statement in this form. -/
theorem exists_pow_succ_apply_eq_iff (σ : Perm (Fin N)) (p : Fin N) (n : ℕ) :
    (∃ k < n, (σ ^ (k + 1)) p = p) ↔ Function.minimalPeriod σ p ≤ n := by
  constructor
  · rintro ⟨k, hk, h⟩
    have hper : Function.IsPeriodicPt σ (k + 1) p := by
      change Function.IsFixedPt (⇑σ)^[k + 1] p
      rw [← Equiv.Perm.coe_pow]
      exact h
    exact (hper.minimalPeriod_le (Nat.succ_pos k)).trans hk
  · intro h
    have hpos := minimalPeriod_pos σ p
    refine ⟨Function.minimalPeriod σ p - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hpos, Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod σ p

-- The period of a moved point is the length of its cycle.
private lemma minimalPeriod_eq_card_support (σ : Perm (Fin N)) {p : Fin N} (hp : σ p ≠ p) :
    Function.minimalPeriod σ p = #(σ.cycleOf p).support := by
  have hc : (σ.cycleOf p).IsCycle := σ.isCycle_cycleOf hp
  have hcp : σ.cycleOf p p ≠ p := by rwa [Equiv.Perm.cycleOf_apply_self]
  have key : ∀ m, (σ ^ m) p = p ↔ orderOf (σ.cycleOf p) ∣ m := by
    intro m
    rw [← Equiv.Perm.cycleOf_pow_apply_self, ← hc.pow_eq_one_iff' hcp, orderOf_dvd_iff_pow_eq_one]
  rw [← hc.orderOf]
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    change Function.IsFixedPt (⇑σ)^[orderOf (σ.cycleOf p)] p
    rw [← Equiv.Perm.coe_pow]
    exact (key _).2 dvd_rfl
  · apply (key _).1
    rw [Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod σ p

-- A period `k ≥ 2` occurs exactly when `k` is in the cycle type.
private lemma exists_minimalPeriod_eq_iff (σ : Perm (Fin N)) {k : ℕ} (hk : 2 ≤ k) :
    (∃ p, Function.minimalPeriod σ p = k) ↔ k ∈ σ.cycleType := by
  rw [Equiv.Perm.cycleType_def, Multiset.mem_map]
  constructor
  · rintro ⟨p, hp⟩
    have hmove : σ p ≠ p := by
      intro h
      have := Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
      omega
    refine ⟨σ.cycleOf p, ?_, ?_⟩
    · exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hmove)
    · simp only [Function.comp_apply]
      rw [← minimalPeriod_eq_card_support σ hmove, hp]
  · rintro ⟨c, hc, hck⟩
    have hc' : c ∈ σ.cycleFactorsFinset := hc
    obtain ⟨hcyc, hca⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc'
    simp only [Function.comp_apply] at hck
    obtain ⟨p, hp⟩ : c.support.Nonempty := Finset.card_pos.1 (by omega)
    have hmove : σ p ≠ p := by
      rw [← hca p hp]
      exact Equiv.Perm.mem_support.1 hp
    refine ⟨p, ?_⟩
    rw [minimalPeriod_eq_card_support σ hmove, ← Equiv.Perm.cycle_is_cycleOf hp hc', hck]

-- A cycle `c` is a cycle factor of exactly `(N - #c.support)!` permutations.
private lemma card_mem_cycleFactorsFinset {c : Perm (Fin N)} (hc : c.IsCycle) :
    #{σ : Perm (Fin N) | c ∈ σ.cycleFactorsFinset} = (N - #c.support).factorial := by
  have h1 : #{σ : Perm (Fin N) | c ∈ σ.cycleFactorsFinset} =
      #{τ : Perm (Fin N) | ∀ a ∈ c.support, τ a = a} := by
    refine Finset.card_equiv (Equiv.mulLeft c⁻¹) fun σ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft,
      Equiv.Perm.mul_apply, Equiv.Perm.mem_cycleFactorsFinset_iff, hc]
    constructor
    · intro h a ha
      rw [← h a ha]
      simp
    · intro h a ha
      have := congrArg c (h a ha)
      simpa [eq_comm] using this
  rw [h1, ← Fintype.card_subtype]
  have h2 := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (fun a => a ∉ c.support))
  rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin] at h2
  rw [h2]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun τ => by simp)

-- For `2k > N`, a permutation has at most one cycle factor with `k` points.
private lemma card_cycleFactors_le_one (σ : Perm (Fin N)) {k : ℕ} (hk : N < 2 * k) :
    #{c ∈ σ.cycleFactorsFinset | #c.support = k} ≤ 1 := by
  refine Finset.card_le_one.2 fun c hc c' hc' => ?_
  by_contra hne
  simp only [Finset.mem_filter] at hc hc'
  have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc.1 hc'.1 hne).disjoint_support
  have := Finset.card_union_of_disjoint hd
  have hle : #(c.support ∪ c'.support) ≤ N := by
    simpa using Finset.card_le_univ (c.support ∪ c'.support)
  omega

/-- **For $N/2 < k \le N$, exactly $N!/k$ of the $N!$ orders of $N$ items have a cycle of length
$k$.** Let $N$ and $k$ be natural numbers with $N < 2k$ and $k \le N$. Then the number of
permutations of $N$ items that have a point whose cycle has length $k$, times $k$, is $N!$.

Source: in substance, E. Curtin and M. Warshauer, *The locker puzzle*, The Mathematical
Intelligencer 28 (2006). Derived here: the statement in this form. -/
theorem card_exists_minimalPeriod_eq_mul {k : ℕ} (hk : N < 2 * k) (hkN : k ≤ N) :
    #{σ : Perm (Fin N) | ∃ p, Function.minimalPeriod σ p = k} * k = N.factorial := by
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · -- `k = 1`, `N = 1`
    obtain rfl : k = 1 := by omega
    obtain rfl : N = 1 := by omega
    have : (Finset.univ.filter fun σ : Perm (Fin 1) => ∃ p, Function.minimalPeriod σ p = 1) =
        Finset.univ := by
      refine Finset.filter_true_of_mem fun σ _ => ⟨0, ?_⟩
      exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
    rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  · -- the `k`-cycles
    set C := (Finset.univ.filter fun c : Perm (Fin N) => c.cycleType = {k})
    have hC := Equiv.Perm.card_of_cycleType_mul_eq (Fin N) {k}
    simp only [Multiset.sum_singleton, Fintype.card_fin, Multiset.mem_singleton, forall_eq,
      Multiset.prod_singleton, Multiset.toFinset_singleton, Finset.prod_singleton,
      Multiset.count_singleton_self, Nat.factorial_one, mul_one, hkN, hk2, and_self,
      ite_true] at hC
    have hCyc : ∀ c ∈ C, c.IsCycle ∧ #c.support = k := by
      intro c hc
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hcyc : c.IsCycle := Equiv.Perm.card_cycleType_eq_one.1 (by simp [hc])
      refine ⟨hcyc, ?_⟩
      have := hcyc.cycleType
      rw [hc] at this
      exact (Multiset.singleton_inj.1 this).symm
    -- each permutation with a `k`-cycle has exactly one such cycle factor
    have hone : ∀ σ : Perm (Fin N), #{c ∈ C | c ∈ σ.cycleFactorsFinset} =
        if ∃ p, Function.minimalPeriod σ p = k then 1 else 0 := by
      intro σ
      have hsub : {c ∈ C | c ∈ σ.cycleFactorsFinset} =
          {c ∈ σ.cycleFactorsFinset | #c.support = k} := by
        ext c
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hc, hm⟩
          refine ⟨hm, ?_⟩
          exact (hCyc c (by simp [C, hc])).2
        · rintro ⟨hm, hck⟩
          refine ⟨?_, hm⟩
          rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.1 hm).1.cycleType, hck]
      rw [hsub]
      have hiff := exists_minimalPeriod_eq_iff σ hk2
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hiff
      by_cases h : ∃ p, Function.minimalPeriod σ p = k
      · rw [ite_eq_left h]
        obtain ⟨c, hc, hck⟩ := hiff.1 h
        refine le_antisymm (card_cycleFactors_le_one σ hk) (Finset.card_pos.2 ⟨c, ?_⟩)
        exact Finset.mem_filter.2 ⟨hc, hck⟩
      · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun c hc hck => h (hiff.2 ⟨c, hc, hck⟩)
    have hcount : #{σ : Perm (Fin N) | ∃ p, Function.minimalPeriod σ p = k} =
        #C * (N - k).factorial := by
      calc #{σ : Perm (Fin N) | ∃ p, Function.minimalPeriod σ p = k}
          = ∑ σ : Perm (Fin N), #{c ∈ C | c ∈ σ.cycleFactorsFinset} := by
            rw [Finset.card_filter]
            exact Finset.sum_congr rfl fun σ _ => (hone σ).symm
        _ = ∑ c ∈ C, #{σ : Perm (Fin N) | c ∈ σ.cycleFactorsFinset} := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
        _ = ∑ c ∈ C, (N - k).factorial := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [card_mem_cycleFactorsFinset (hCyc c hc).1, (hCyc c hc).2]
        _ = #C * (N - k).factorial := by rw [Finset.sum_const, smul_eq_mul]
    rw [hcount, ← hC]
    ring

-- A period is at most the number of items.
private lemma minimalPeriod_le_card (σ : Perm (Fin N)) (p : Fin N) :
    Function.minimalPeriod σ p ≤ N := by
  by_cases h : σ p = p
  · rw [Function.minimalPeriod_eq_one_iff_isFixedPt.2 h]
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt p.isLt)).ne'
  · rw [minimalPeriod_eq_card_support σ h]
    simpa using Finset.card_le_univ (σ.cycleOf p).support

-- Two different periods above `n` cannot occur among `2n` items.
private lemma not_two_periods {n : ℕ} (σ : Perm (Fin (2 * n))) {k k' : ℕ} (hk : n < k)
    (hk' : n < k') (hne : k ≠ k') (h : ∃ p, Function.minimalPeriod σ p = k)
    (h' : ∃ p, Function.minimalPeriod σ p = k') : False := by
  obtain ⟨p, hp⟩ := h
  have hn : 1 ≤ n := by have := p.isLt; omega
  replace h : ∃ p, Function.minimalPeriod σ p = k := ⟨p, hp⟩
  have hm := (exists_minimalPeriod_eq_iff σ (by omega : 2 ≤ k)).1 h
  have hm' := (exists_minimalPeriod_eq_iff σ (by omega : 2 ≤ k')).1 h'
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hm
  rw [ht, Multiset.mem_cons] at hm'
  obtain ⟨t', ht'⟩ := Multiset.exists_cons_of_mem (hm'.resolve_left (Ne.symm hne))
  have hsum := Equiv.Perm.sum_cycleType_le σ
  rw [ht, ht', Multiset.sum_cons, Multiset.sum_cons, Fintype.card_fin] at hsum
  omega

-- The sum `1/(n + 1) + ⋯ + 1/(2n)` is less than `log 2`.
private lemma sum_Ioc_inv_lt_log_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Ioc n (2 * n), (1 : ℝ) / k < Real.log 2 := by
  have hstep : ∀ k ∈ Ioc n (2 * n), (1 : ℝ) / k < Real.log k - Real.log ((k : ℝ) - 1) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := by
      have := (Finset.mem_Ioc.1 hk).1
      exact_mod_cast (by omega : 2 ≤ k)
    have h1 : (0 : ℝ) < ((k : ℝ) - 1) / k := div_pos (by linarith) (by linarith)
    have hne : ((k : ℝ) - 1) / k ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (by linarith)]
      linarith
    have hlt := Real.log_lt_sub_one_of_pos h1 hne
    rw [Real.log_div (by linarith) (by linarith)] at hlt
    have he : ((k : ℝ) - 1) / k - 1 = -(1 / k) := by
      field_simp
      ring
    linarith
  have htel : ∀ m, ∑ k ∈ Ioc n (n + m), (Real.log k - Real.log ((k : ℝ) - 1)) =
      Real.log (n + m : ℕ) - Real.log n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih]
      push_cast
      ring_nf
  have hne : (Ioc n (2 * n)).Nonempty := ⟨2 * n, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  calc ∑ k ∈ Ioc n (2 * n), (1 : ℝ) / k
      < ∑ k ∈ Ioc n (2 * n), (Real.log k - Real.log ((k : ℝ) - 1)) :=
        Finset.sum_lt_sum_of_nonempty hne hstep
    _ = Real.log (2 * n : ℕ) - Real.log n := by rw [two_mul, htel n]
    _ = Real.log 2 := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        push_cast
        rw [Real.log_mul (by norm_num) hn0]
        ring

/-- **For every $n$ and a uniformly random order of the numbers in the boxes, all $2n$ prisoners
succeed with probability $1 - \sum_{n < k \le 2n} 1/k$, and for $n \ge 1$ this exceeds
$1 - \log 2$.** For every $n$, the share of the $(2n)!$ permutations of $2n$ items in which every
cycle has length at most $n$ is $1 - \sum_{k = n + 1}^{2n} 1/k$; for $n \ge 1$ this share is greater
than $1 - \log 2$. For $n = 0$ the sum is empty and the share is $1$.

Source: in substance, A. Gál and P. B. Miltersen, *The cell probe complexity of succinct data
structures*, ICALP 2003, and E. Curtin and M. Warshauer, *The locker puzzle*, The Mathematical
Intelligencer 28 (2006). Derived here: the statement in this form. -/
theorem card_forall_minimalPeriod_le (n : ℕ) :
    (#{σ : Perm (Fin (2 * n)) | ∀ p, Function.minimalPeriod σ p ≤ n} : ℝ) /
        (2 * n).factorial = 1 - ∑ k ∈ Ioc n (2 * n), (1 : ℝ) / k ∧
      (1 ≤ n → 1 - Real.log 2 < 1 - ∑ k ∈ Ioc n (2 * n), (1 : ℝ) / k) := by
  refine ⟨?_, fun hn => by linarith [sum_Ioc_inv_lt_log_two hn]⟩
  set A := (Finset.univ.filter fun σ : Perm (Fin (2 * n)) => ∀ p, Function.minimalPeriod σ p ≤ n)
  set B : ℕ → Finset (Perm (Fin (2 * n))) :=
    fun k => Finset.univ.filter fun σ => ∃ p, Function.minimalPeriod σ p = k
  have hcompl : (Finset.univ.filter fun σ : Perm (Fin (2 * n)) =>
      ¬ ∀ p, Function.minimalPeriod σ p ≤ n) = (Ioc n (2 * n)).biUnion B := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ioc,
      B, not_forall, not_le]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨_, ⟨hp, minimalPeriod_le_card σ p⟩, p, rfl⟩
    · rintro ⟨k, ⟨hk, -⟩, p, rfl⟩
      exact ⟨p, hk⟩
  have hdisj : (Ioc n (2 * n) : Set ℕ).PairwiseDisjoint B := by
    intro k hk k' hk' hne
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at hk hk'
    refine Finset.disjoint_filter.2 fun σ _ h h' => not_two_periods σ hk.1 hk'.1 hne h h'
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Perm (Fin (2 * n)))))
    (fun σ : Perm (Fin (2 * n)) => ∀ p, Function.minimalPeriod σ p ≤ n)
  rw [hcompl, Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hcard
  have hB : ∀ k ∈ Ioc n (2 * n), (#(B k) : ℝ) = (2 * n).factorial / k := by
    intro k hk
    have hk' := Finset.mem_Ioc.1 hk
    have h := card_exists_minimalPeriod_eq_mul (N := 2 * n) (k := k) (by omega) hk'.2
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [eq_div_iff hk0]
    exact_mod_cast h
  have hA : (#A : ℝ) = (2 * n).factorial - ∑ k ∈ Ioc n (2 * n), (#(B k) : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hcard
    push_cast at this
    linarith
  have hf : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  rw [hA, Finset.sum_congr rfl hB, sub_div, div_self hf, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

end MathlibExt.Combinatorics.Enumerative.LockerPuzzle
