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
range counting problem: a multiset of weighted grid points grows by insertions, and a query
point asks for the total weight of the stored points it dominates.

## References

* [K. G. Larsen, *The cell probe complexity of dynamic range counting*][larsen2012cell]
-/

public section

namespace Cslib.Algorithms.Lean.CellProbe

open scoped NNReal

/-- The total weight of the weighted points of `S`, with multiplicity, that `q` dominates. -/
private def dominanceSum (n b : ℕ) (S : Multiset ((Fin n × Fin n) × Fin (2 ^ b)))
    (q : Fin n × Fin n) : ℕ :=
  ((S.filter fun pw => pw.1.1 ≤ q.1 ∧ pw.1.2 ≤ q.2).map fun pw => (pw.2 : ℕ)).sum

/-- **Dynamic weighted orthogonal range counting.** Fix a size $n$. A structure for this
two-dimensional dynamic problem maintains a multiset $S$ of weighted points $p \in [n]^2$, each
with a weight $\omega(p) \in \{0, \dots, 2^{b(n)} - 1\}$, where the source takes
$b(n) = \Theta(\lg n)$. The multiset $S$ starts empty, each update inserts one weighted point,
and a query $q = (x, y) \in [n]^2$ is answered by $\sum \omega(p)$ over the points
$p = (x', y')$ of $S$, counted with multiplicity, that $q$ dominates, that is, with $x' \le x$
and $y' \le y$. `weightedDominanceRangeCounting b cells width t_u t_q lasVegas` is the type of
structures for this problem in the dynamic cell-probe model of `amortizedCellProbeStructure`,
with `cells n` memory cells of `width n` bits, amortized update cost `t_u n` and amortized query
cost `t_q n`, Las Vegas when `lasVegas = true` and Monte Carlo otherwise. In it, $[n]$ is
`Fin n`, that is $\{0, \dots, n - 1\}$ in its usual order; an update, a weighted point, is a
pair `(p, ω(p))` with `ω(p) : Fin (2 ^ b n)`; the logical state is a `Multiset` of such pairs,
initially `0`; the update `u` sends `S` to `u ::ₘ S`; and answers are natural numbers. The
definition takes any weight length $b$; the bound $b(n) = \Theta(\lg n)$ is not part of it.

Source: [K. G. Larsen, *The cell probe complexity of dynamic range counting* (Abstract, p. 1;
§1, pp. 2–3; §4, p. 11)][larsen2012cell], conference version in STOC 2012 (not read;
unverified). -/
def weightedDominanceRangeCounting (b : ℕ → ℕ) (cells width : ℕ → ℕ) (t_u t_q : ℕ → ℝ≥0)
    (lasVegas : Bool) : Type :=
  amortizedCellProbeStructure (fun n => Multiset ((Fin n × Fin n) × Fin (2 ^ b n)))
    (fun n => (Fin n × Fin n) × Fin (2 ^ b n)) (fun n => Fin n × Fin n) (fun _ => ℕ)
    (fun _ => 0) (fun _ S u => u ::ₘ S) (fun n S q => dominanceSum n (b n) S q) cells width
    t_u t_q lasVegas

/-- **Unfolding dynamic weighted orthogonal range counting.** For a weight length $b$ and given
cell counts, word widths, amortized costs and correctness mode, the structures of the weighted
dominance problem are exactly the structures of the dynamic cell-probe model for the problem whose
state for size $n$ is a finite multiset $S$ of weighted points of $[n]^2$ with weights in
$\{0, \dots, 2^{b(n)} - 1\}$, which starts empty, in which an update inserts one weighted point,
and in which a query $q = (x, y)$ is answered by $\sum \omega(p)$ over the points $p = (x', y')$ of
$S$, counted with multiplicity, with $x' \le x$ and $y' \le y$.

Source: derived here. -/
theorem weightedDominanceRangeCounting_eq (b : ℕ → ℕ) (cells width : ℕ → ℕ)
    (t_u t_q : ℕ → ℝ≥0) (lasVegas : Bool) :
    weightedDominanceRangeCounting b cells width t_u t_q lasVegas =
      amortizedCellProbeStructure (fun n => Multiset ((Fin n × Fin n) × Fin (2 ^ b n)))
        (fun n => (Fin n × Fin n) × Fin (2 ^ b n)) (fun n => Fin n × Fin n) (fun _ => ℕ)
        (fun _ => 0) (fun _ S u => u ::ₘ S)
        (fun _ S q => ((S.filter fun pw => pw.1.1 ≤ q.1 ∧ pw.1.2 ≤ q.2).map
          fun pw => (pw.2 : ℕ)).sum)
        cells width t_u t_q lasVegas := by
  unfold weightedDominanceRangeCounting dominanceSum
  rfl

end Cslib.Algorithms.Lean.CellProbe
