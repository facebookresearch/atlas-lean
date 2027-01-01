/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DataStructures.AmortizedCellProbe
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Multiset.Filter

/-!
# Dynamic weighted orthogonal range counting

Structures in the dynamic cell-probe model for the two-dimensional dynamic weighted orthogonal
range counting problem: a multiset of weighted grid points grows by insertions, at most $n$ of
them on the grid $[n]^2$, and a query point asks for the total weight of the stored points it
dominates.

For each $n$ the memory has only finitely many contents, while the answer to a query grows without
end if points of positive weight are inserted again and again. So the definition asks for right
answers after at most $n$ insertions, not after every sequence of operations.

## References

* [K. G. Larsen, *The cell probe complexity of dynamic range counting*][larsen2012cell]
-/

public section

namespace Cslib.Algorithms.Lean.CellProbe

open scoped ENNReal NNReal

/-- The total weight of the weighted points of `S`, with multiplicity, that `q` dominates. -/
private def dominanceSum (n b : ℕ) (S : Multiset ((Fin n × Fin n) × Fin (2 ^ b)))
    (q : Fin n × Fin n) : ℕ :=
  ((S.filter fun pw => pw.1.1 ≤ q.1 ∧ pw.1.2 ≤ q.2).map fun pw => (pw.2 : ℕ)).sum

/-- **Dynamic weighted orthogonal range counting.** Fix a size $n$. A structure for this
two-dimensional dynamic problem maintains a multiset $S$ of weighted points $p \in [n]^2$, each
with a weight $\omega(p) \in \{0, \dots, 2^{b(n)} - 1\}$, where the source takes
$b(n) = \Theta(\lg n)$. The multiset $S$ starts empty, each update inserts one weighted point,
there are at most $n$ insertions, and a query $q = (x, y) \in [n]^2$ is answered by
$\sum \omega(p)$ over the points $p = (x', y')$ of $S$, counted with multiplicity, that $q$
dominates, that is, with $x' \le x$ and $y' \le y$.
`weightedDominanceRangeCounting b cells width t_u t_q lasVegas` is the type of structures for
this problem in the dynamic cell-probe model of `amortizedCellProbeStructure`, with `cells n`
memory cells of `width n` bits, amortized update cost `t_u n` and amortized query cost `t_q n`,
Las Vegas when `lasVegas = true` and Monte Carlo otherwise, except that the cost bound and the
correctness condition of that model are required only for the finite sequences of operations with
at most $n$ insertions, and any number of queries, in any order. After more than $n$ insertions
nothing is required. Here $[n]$ is `Fin n`, that is $\{0, \dots, n - 1\}$ in its usual order;
an update, a weighted point, is a pair `(p, ω(p))` with `ω(p) : Fin (2 ^ b n)`; the logical state
is a `Multiset` of such pairs, initially `0`; the update `u` sends `S` to `u ::ₘ S`; and answers
are natural numbers. The definition takes any weight length $b$; the bound
$b(n) = \Theta(\lg n)$ is not part of it.

Source: [K. G. Larsen, *The cell probe complexity of dynamic range counting* (Abstract, p. 1;
§1, pp. 2–3; §4, p. 11)][larsen2012cell], conference version in STOC 2012 (not read;
unverified). -/
def weightedDominanceRangeCounting (b : ℕ → ℕ) (cells width : ℕ → ℕ) (t_u t_q : ℕ → ℝ≥0)
    (lasVegas : Bool) : Type :=
  { x : (n : ℕ) → DynamicPrograms ((Fin n × Fin n) × Fin (2 ^ b n)) (Fin n × Fin n) ℕ
      (cells n) (width n) //
    (∀ n (ops : List (((Fin n × Fin n) × Fin (2 ^ b n)) ⊕ (Fin n × Fin n))),
      ops.countP Sum.isLeft ≤ n →
        expectedProbes (x n) ops ≤
          (ops.countP Sum.isLeft : ℝ≥0∞) * (t_u n : ℝ≥0∞) +
          (ops.countP Sum.isRight : ℝ≥0∞) * (t_q n : ℝ≥0∞)) ∧
    (if lasVegas = true then
      ∀ n (ops : List (((Fin n × Fin n) × Fin (2 ^ b n)) ⊕ (Fin n × Fin n))),
        ops.countP Sum.isLeft ≤ n → ∀ q : Fin n × Fin n,
          ∀ r ∈ (runOperations (x n) (ops ++ [Sum.inr q])).support,
            r.2.2 = some (dominanceSum n (b n) (logicalState 0 (fun S u => u ::ₘ S) ops) q)
    else
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ n, n₀ ≤ n → ∀ ops : List (((Fin n × Fin n) × Fin (2 ^ b n)) ⊕ (Fin n × Fin n)),
          ops.countP Sum.isLeft ≤ n → ∀ q : Fin n × Fin n,
            ENNReal.ofReal (1 - (n : ℝ) ^ (-c)) ≤
              (runOperations (x n) (ops ++ [Sum.inr q])).toOuterMeasure
                {r | r.2.2 =
                  some (dominanceSum n (b n) (logicalState 0 (fun S u => u ::ₘ S) ops) q)}) }

/-- **Unfolding dynamic weighted orthogonal range counting.** Fix a weight length $b$, cell counts
$s$ (`cells`), word widths $w$ (`width`), amortized costs $t_u$ and $t_q$, and a correctness mode.
A structure of the weighted dominance problem is exactly a family that gives, for each size $n$,
a distribution of initial memories of $s(n)$ cells of $w(n)$ bits, a distribution of cell-probe
programs for each insertion of a weighted point of $[n]^2$ with weight in
$\{0, \dots, 2^{b(n)} - 1\}$, and one for each query in $[n]^2$, with the following two properties.
First, for every $n$, every finite sequence of $m_u \le n$ insertions and $m_q$ queries, in any
order, has an expected total number of probes of at most $m_u t_u(n) + m_q t_q(n)$. Second, a
query $q = (x, y)$ asked after a finite sequence with at most $n$ insertions is answered by
$\sum \omega(p)$ over the inserted points $p = (x', y')$, counted with multiplicity, with
$x' \le x$ and $y' \le y$: if `lasVegas = true`, for every $n$ and in every outcome of positive
probability; otherwise with probability at least $1 - n^{-c}$ for every $n \ge n_0$, where the
real $c > 0$ and the natural number $n_0 \ge 2$ are the same for all sizes, sequences and queries.

Source: derived here. -/
theorem weightedDominanceRangeCounting_eq (b : ℕ → ℕ) (cells width : ℕ → ℕ)
    (t_u t_q : ℕ → ℝ≥0) (lasVegas : Bool) :
    weightedDominanceRangeCounting b cells width t_u t_q lasVegas =
      { x : (n : ℕ) → DynamicPrograms ((Fin n × Fin n) × Fin (2 ^ b n)) (Fin n × Fin n) ℕ
          (cells n) (width n) //
        (∀ n (ops : List (((Fin n × Fin n) × Fin (2 ^ b n)) ⊕ (Fin n × Fin n))),
          ops.countP Sum.isLeft ≤ n →
            expectedProbes (x n) ops ≤
              (ops.countP Sum.isLeft : ℝ≥0∞) * (t_u n : ℝ≥0∞) +
              (ops.countP Sum.isRight : ℝ≥0∞) * (t_q n : ℝ≥0∞)) ∧
        (if lasVegas = true then
          ∀ n (ops : List (((Fin n × Fin n) × Fin (2 ^ b n)) ⊕ (Fin n × Fin n))),
            ops.countP Sum.isLeft ≤ n → ∀ q : Fin n × Fin n,
              ∀ r ∈ (runOperations (x n) (ops ++ [Sum.inr q])).support,
                r.2.2 = some (((logicalState 0 (fun S u => u ::ₘ S) ops).filter
                  fun pw => pw.1.1 ≤ q.1 ∧ pw.1.2 ≤ q.2).map
                    fun pw => (pw.2 : ℕ)).sum
        else
          ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
            ∀ n, n₀ ≤ n →
              ∀ ops : List (((Fin n × Fin n) × Fin (2 ^ b n)) ⊕ (Fin n × Fin n)),
                ops.countP Sum.isLeft ≤ n → ∀ q : Fin n × Fin n,
                  ENNReal.ofReal (1 - (n : ℝ) ^ (-c)) ≤
                    (runOperations (x n) (ops ++ [Sum.inr q])).toOuterMeasure
                      {r | r.2.2 = some (((logicalState 0 (fun S u => u ::ₘ S) ops).filter
                        fun pw => pw.1.1 ≤ q.1 ∧ pw.1.2 ≤ q.2).map
                          fun pw => (pw.2 : ℕ)).sum}) } := by
  unfold weightedDominanceRangeCounting dominanceSum
  rfl

end Cslib.Algorithms.Lean.CellProbe
