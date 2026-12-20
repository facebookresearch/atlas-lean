/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adaptive binary splitting for group testing

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428 (upper bound), and §22.7, Exercise
22.1, p. 429.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting

open Finset

variable {N : ℕ}

/-- **Boolean pool test.**
For a hidden set $S$ and a queried pool $P$ of individuals in a population of size $N$,
return true exactly when some member of $P$ belongs to $S$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.6, Theorem 22.6.1, and §22.7, Exercise 22.1, pp. 428–429
(group-testing oracle). -/
@[expose] def poolTest (s p : Finset (Fin N)) : Bool := decide ((s ∩ p).Nonempty)

private abbrev Result (N : ℕ) := Finset (Fin N) × List (Finset (Fin N))

private def pool (h j : ℕ) : Finset (Fin N) := univ.filter fun i ↦ i.val / 2 ^ h = j

private def visit (ask : Finset (Fin N) → Bool) : ℕ → ℕ → Result N
  | 0, j =>
    let p := pool 0 j
    (if ask p then p else ∅, [p])
  | h + 1, j =>
    let p := pool (h + 1) j
    if ask p then
      let l := visit ask h (2 * j)
      let r := visit ask h (2 * j + 1)
      (l.1 ∪ r.1, p :: (l.2 ++ r.2))
    else (∅, [p])

private def forest (run : ℕ → Result N) : ℕ → Result N
  | 0 => (∅, [])
  | d + 1 =>
    let old := forest run d
    let next := run d
    (old.1 ∪ next.1, old.2 ++ next.2)

/-- **Adaptive group splitting with a realized query trace.**
Given a population of size $N$, a positive block count $d$, and a Boolean pool oracle, scan $d$
blocks of width $2^h$ where $h=\lceil\log_2\lceil N/d\rceil\rceil$ for $N>0$, and $h=0$
for $N=0$. Ignore positions outside the population. Test each block once. After a positive test,
split the block into two halves if its width exceeds one. Return the detected set and the list of
queried pools in execution order. Correctness
requires the oracle to return the Boolean OR of the hidden membership bits in its pool.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428, and §22.7, Exercise 22.1, p. 429,
give the asymptotic adaptive test count and ask for the upper-bound scheme. The padded blocks,
recursive two-child splitting and explicit query trace are defined here. -/
def recover (d : ℕ) (ask : Finset (Fin N) → Bool) : Finset (Fin N) × List (Finset (Fin N)) :=
  forest (visit ask (Nat.clog 2 (N ⌈/⌉ d))) d

private def part (s : Finset (Fin N)) (h j : ℕ) := s.filter fun i ↦ i.val / 2 ^ h = j

private lemma hit (s : Finset (Fin N)) (h j : ℕ) :
    poolTest s (pool h j) = true ↔ (part s h j).Nonempty := by
  have he : s ∩ pool h j = part s h j := by ext; simp [pool, part]
  simp [poolTest, he]

private lemma visit_spec (s : Finset (Fin N)) (h j : ℕ) :
    (visit (poolTest s) h j).1 = part s h j ∧
      (visit (poolTest s) h j).2.length ≤ 1 + 2 * h * (part s h j).card := by
  induction h generalizing j with
  | zero =>
    simp only [visit, List.length_singleton, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, le_refl,
      and_true]
    split_ifs with hp
    · obtain ⟨z, hz⟩ := (hit s 0 j).mp hp
      have hz' := mem_filter.mp hz
      ext x
      simp only [pool, part, pow_zero, Nat.div_one, mem_filter, mem_univ, true_and]
      have hi : z.val = j := by simpa using hz'.2
      exact ⟨fun hx ↦ ⟨(Fin.ext (hx.trans hi.symm) : x = z) ▸ hz'.1, hx⟩, And.right⟩
    · exact (not_nonempty_iff_eq_empty.mp (fun h ↦ hp ((hit s 0 j).mpr h))).symm
  | succ h ih =>
    have hparts : part s (h + 1) j = part s h (2 * j) ∪ part s h (2 * j + 1) := by
      ext x
      simp only [part, mem_filter, mem_union, pow_succ, ← Nat.div_div_eq_div_mul]
      rw [← and_or_left]
      exact and_congr_right' (by omega)
    have hdis : Disjoint (part s h (2 * j)) (part s h (2 * j + 1)) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hl := (mem_filter.mp hx).2
      have hr := (mem_filter.mp hy).2
      omega
    rw [visit]
    split_ifs with hp
    · obtain ⟨hl, cl⟩ := ih (2 * j)
      obtain ⟨hr, cr⟩ := ih (2 * j + 1)
      have hpos := card_pos.mpr ((hit s (h + 1) j).mp hp)
      dsimp only
      refine ⟨by rw [hl, hr, ← hparts], ?_⟩
      have hc := congrArg card hparts
      rw [card_union_of_disjoint hdis] at hc
      simp only [List.length_cons, List.length_append]
      rw [Nat.mul_succ, Nat.add_mul, hc, Nat.mul_add]
      omega
    · have he := not_nonempty_iff_eq_empty.mp (fun h ↦ hp ((hit s _ _).mpr h))
      simp [he]

private lemma forest_spec (run : ℕ → Result N) (d : ℕ) :
    (forest run d).1 = (range d).biUnion (fun j ↦ (run j).1) ∧
      (forest run d).2.length = ∑ j ∈ range d, (run j).2.length := by
  induction d with
  | zero => simp [forest]
  | succ d ih => simp [forest, ih.1, ih.2, range_add_one, Nat.add_comm, union_comm]

/-- **Recovery and the adaptive query bound.**
For any population of size $N$, any $d>0$, and any hidden set $S$, the Boolean OR oracle gives
exact recovery. With $h=\lceil\log_2\lceil N/d\rceil\rceil$ (zero if $N=0$), the realized
number of queries is at most $d+2h|S|$. In particular, when $1\le d\le N$ and $|S|\le d$,
this is at most $d(1+2h)$, including $d=N$ where $h=0$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428, and §22.7, Exercise 22.1, p. 429,
state the asymptotic test count and ask for its upper bound. Exact recovery and the realized
bound $d+2h|S|$ for the specified padded algorithm are proved here. -/
theorem recover_spec {d : ℕ} (hd : 0 < d) (s : Finset (Fin N)) :
    let h := Nat.clog 2 (N ⌈/⌉ d)
    (recover d (poolTest s)).1 = s ∧ (recover d (poolTest s)).2.length ≤ d + 2 * h * s.card := by
  let h := Nat.clog 2 (N ⌈/⌉ d)
  let run := visit (poolTest s) h
  have hfit : N ≤ d * 2 ^ h := (ceilDiv_le_iff_le_mul hd).mp (Nat.le_pow_clog (by decide) _)
  have hidx (x : Fin N) : x.val / 2 ^ h < d :=
    (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (x.isLt.trans_le hfit)
  obtain ⟨hu, hc⟩ := forest_spec run d
  have hr (j : ℕ) := visit_spec s h j
  change (forest run d).1 = s ∧ (forest run d).2.length ≤ _
  constructor
  · rw [hu]
    ext x
    simp only [mem_biUnion, mem_range]
    exact ⟨fun ⟨j, _, hj⟩ ↦ (mem_filter.mp ((hr j).1 ▸ hj)).1,
      fun hx ↦ ⟨_, hidx x, (hr _).1 ▸ mem_filter.mpr ⟨hx, rfl⟩⟩⟩
  · rw [hc]
    have hsum : ∑ j ∈ range d, (part s h j).card = s.card :=
      (card_eq_sum_card_fiberwise (f := fun x : Fin N ↦ x.val / 2 ^ h)
        (fun x _ ↦ mem_range.mpr (hidx x))).symm
    calc
      _ ≤ ∑ j ∈ range d, (1 + 2 * h * (part s h j).card) := sum_le_sum fun j _ ↦ (hr j).2
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hsum]; simp [h]

/-- **Sparsity-budget query bound.**
For $d>0$ and any hidden set of size at most $d$ among $N$ individuals, the trace length is at
most $d(1+2h)$ with $h$ the least natural number satisfying $N\le d2^h$. For $N\ge d$, this
height is $\lceil\log_2(N/d)\rceil$, so the bound is $O(d(1+\log(N/d)))$. The additive $d$
counts the initial block tests even when $N=d$ or the hidden set is empty.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.6, Theorem 22.6.1, p. 428, and §22.7, Exercise 22.1, p. 429,
state the asymptotic count and ask for the adaptive upper bound. Here $d(1+2h)$ includes the
initial $d$ tests, including when $d=N$; no lower bound is proved. -/
theorem queries_le {d : ℕ} (hd : 0 < d) (s : Finset (Fin N)) (hs : s.card ≤ d) :
    (recover d (poolTest s)).2.length ≤ d * (1 + 2 * Nat.clog 2 (N ⌈/⌉ d)) := by
  refine (recover_spec hd s).2.trans ?_
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _

end MathlibExt.Combinatorics.Coding.AdaptiveGroupSplitting
