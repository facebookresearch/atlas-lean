/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ErdosProblem343.Finite

/-!
# An infinite progression in the subset sums of a dense multiset

A finite prefix supplies the start and step. At each subsequent power of eight, divide the
new terms into packets whose sums are multiples of the same step. The lower bound on the
prefix count keeps the progression long enough to absorb every packet.

The statement carries the UnsolvedMath v1.8.0 dataset credit (`ulamai/UnsolvedMath`, CC BY 4.0,
record `UM-30006830`, `EP-343`) (not read; unverified).

## References

* [T. F. Bloom, *Erdős Problem 343* (problem entry)][bloom2026erdos343] (not read; unverified).
* [P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number theory*
  (p. 54)][erdosgraham1980oldnew] (not read; unverified).
* [E. Szemerédi and V. Vu, *Long arithmetic progressions in sumsets: thresholds and bounds*
  (Theorem 6.3)][szemeredivu2006longprogressions] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DenseMultisetSubcompleteErdosProblem343Wanted

open Filter

/-- `P(A)` for the multiset `A` containing `m n` copies of each positive integer `n`: the sums
`∑_{n ∈ T} j n * n` over finite sets `T` of positive integers and `j n ≤ m n`. -/
def multisetSubsetSums (m : ℕ → ℕ) : Set ℕ :=
  {s | ∃ (T : Finset ℕ) (j : ℕ → ℕ), (∀ n ∈ T, 0 < n ∧ j n ≤ m n) ∧ s = ∑ n ∈ T, j n * n}

/-- Erdős Problem 343, with `|A ∩ {1, …, N}| ≫ N` read as `≥ C N` for a suitable absolute
constant `C`: every multiset of positive integers with at least `C N` elements in `[1, N]`
(counted with multiplicity) for all large `N` is subcomplete. -/
def denseMultisetSubcomplete : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, C * N ≤ ∑ n ∈ Finset.Icc 1 N, (m n : ℝ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, a + i * d ∈ multisetSubsetSums m

open MathlibExt.NumberTheory.MultisetProgression

private def terms (m : ℕ → ℕ) (S : Finset ℕ) : Multiset ℕ :=
  ∑ x ∈ S, Multiset.replicate (m x) x

private lemma card_terms (m : ℕ → ℕ) (S : Finset ℕ) :
    (terms m S).card = ∑ x ∈ S, m x := by simp [terms, Multiset.card_sum]

private lemma value_mem {m : ℕ → ℕ} {S : Finset ℕ} {x : ℕ} (hx : x ∈ terms m S) : x ∈ S := by
  obtain ⟨y, hy, hxy⟩ := Multiset.mem_sum.mp hx
  exact Multiset.eq_of_mem_replicate hxy ▸ hy

private lemma count_terms (m : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :
    (terms m S).count x ≤ m x := by
  classical
  simp only [terms, Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq']
  split <;> omega

private abbrev initial (m : ℕ → ℕ) (n : ℕ) := terms m (Finset.Icc 1 n)

private lemma split_initial (m : ℕ → ℕ) {n : ℕ} :
    initial m n + terms m (Finset.Ioc n (8 * n)) = initial m (8 * n) := by
  have hu : Finset.Icc 1 n ∪ Finset.Ioc n (8 * n) = Finset.Icc 1 (8 * n) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 n) (Finset.Ioc n (8 * n)) := by
    simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  simp only [initial, terms, ← Finset.sum_union hd, hu]

private lemma grow {m : ℕ → ℕ} {n a d l : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    (hc : 1024 * n ≤ (initial m n).card) (hl : (initial m n).card ≤ 64 * (l + n))
    (h : Covers (initial m n) a d l) :
    ∃ L, (initial m (8 * n)).card ≤ 64 * (L + 8 * n) ∧ Covers (initial m (8 * n)) a d L := by
  let q := terms m (Finset.Ioc n (8 * n))
  obtain ⟨L, _, hgain, hL⟩ := extend h hd q (by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp (value_mem hx)
    exact ⟨by omega, by omega⟩)
  have he : initial m n + q = initial m (8 * n) := split_initial m
  have hcard := congrArg Multiset.card he
  rw [Multiset.card_add] at hcard
  exact ⟨L, by omega, he ▸ hL⟩

private lemma in_subset_sums {m : ℕ → ℕ} {n : ℕ} {t : Multiset ℕ} (ht : t ≤ initial m n) :
    t.sum ∈ multisetSubsetSums m := by
  refine ⟨t.toFinset, fun x ↦ t.count x, ?_, ?_⟩
  · intro x hx
    have hm := value_mem (Multiset.mem_of_le ht (Multiset.mem_toFinset.mp hx))
    exact ⟨(Finset.mem_Icc.mp hm).1, (Multiset.count_le_of_le x ht).trans (count_terms ..)⟩
  · simpa using Finset.sum_multiset_map_count t id

/--
Resolved true: Szemerédi and Vu proved Folkman's conjecture (their Theorem 6.3): for a suitable
absolute constant `C`, every multiset of positive integers with at least `C N` elements in `[1, N]`
(counted with multiplicity) for all large `N` is subcomplete. Folkman's examples with `≫ N^{1-ε}`
show the exponent cannot be lowered. erdosproblems.com/343 lists the problem as proved. Source: T.
F. Bloom, Erdős Problems, Problem #343, https://www.erdosproblems.com/343 (status PROVED (LEAN)); P.
Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory (1980), p.
54; resolution: E. Szemerédi and V. Vu, Long arithmetic progressions in sumsets: thresholds and
bounds, J. Amer. Math. Soc. (2006), 119-169, arXiv:math/0507539, Theorem 6.3 (Folkman's Conjecture
6.1): there is a constant C such that every non-decreasing sequence a_1 ≤ a_2 ≤ ⋯ of positive
integers with A(n) ≥ Cn for all sufficiently large n, A(n) counting the terms between 1 and n, is
subcomplete; erdosproblems.com/343: the question was answered yes by Szemerédi and Vu; Folkman had
the case |A ∩ [1, N]| ≫ N^{1+ε} and a non-subcomplete multiset with ≫ N^{1-ε},
https://arxiv.org/abs/math/0507539.
-/
public theorem denseMultisetSubcomplete_holds : denseMultisetSubcomplete := by
  refine ⟨1024, by norm_num, ?_⟩
  intro m hdense
  obtain ⟨k, hk⟩ := eventually_atTop.1 hdense
  have hc (n : ℕ) (hn : k ≤ n) : 1024 * n ≤ (initial m n).card := by
    rw [card_terms]
    exact_mod_cast hk n hn
  let R (j : ℕ) := 8 ^ (k + j)
  have hR (j : ℕ) : k + j ≤ R j := (Nat.lt_pow_self (by decide : 1 < 8)).le
  have hsucc (j : ℕ) : R (j + 1) = 8 * R j := by simp [R, ← Nat.add_assoc, pow_succ, Nat.mul_comm]
  obtain ⟨a, d, l, hd, hdr, hsize, h⟩ := finite_progression k (initial m (8 ^ k))
    (fun x hx ↦ Finset.mem_Icc.mp (value_mem hx))
    (hc _ (Nat.lt_pow_self (by decide : 1 < 8)).le)
  have hbound (j : ℕ) : d ≤ R j := hdr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hall (j : ℕ) : ∃ L, (initial m (R j)).card ≤ 64 * (L + R j) ∧
      Covers (initial m (R j)) a d L := by
    induction j with
    | zero => exact ⟨l, hsize, h⟩
    | succ j ih =>
      obtain ⟨l', hl', h'⟩ := ih
      rw [hsucc]
      exact grow hd (hbound j) (hc _ (by have h₁ := hR j; omega)) hl' h'
  refine ⟨a, d, hd, fun i ↦ ?_⟩
  obtain ⟨L, hL, hrun⟩ := hall i
  have hir := hR i
  have hcount := hc (R i) (by omega)
  obtain ⟨t, ht, he⟩ := hrun i (by omega)
  exact he ▸ in_subset_sums ht

end MathlibExt.NumberTheory.DenseMultisetSubcompleteErdosProblem343Wanted
