/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Approximate near-neighbour search at a fixed radius

For a finite point set $P$ in a metric space, a radius $r > 0$, and a factor $c > 1$,
a query with a point of $P$ at distance at most $r$ must return a point of $P$ at distance
at most $cr$. A query without such a witness imposes no requirement beyond membership in
$P$ if a point is returned. An empty $P$ therefore never supplies a witness.

A deterministic index must meet the response condition for every query. For a randomized index,
the same condition describes valid responses at each outcome of the randomness. The no-answer
failure event occurs when the query has a witness but the index returns `none`. No algorithm
or probability bound is specified here.

## References

* Sariel Har-Peled, Piotr Indyk and Rajeev Motwani,
  *Approximate Nearest Neighbor: Towards Removing the Curse of Dimensionality*,
  Theory of Computing 8(14) (2012), 321–350, Definition 1.2 (p. 327), using the closed
  balls of §1.2. <https://theoryofcomputing.org/articles/v008a014/>
* Piotr Indyk and Rajeev Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*, Proceedings of the 30th Annual ACM Symposium on Theory of Computing
  (STOC 1998), 604–613, the precursor under point location in equal balls.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

variable {X : Type*} [MetricSpace X]

/-- **Approximate near-neighbour response.** Let $P$ be a finite point set in a metric space,
$r > 0$ a fixed radius, and $c > 1$ an approximation factor. For any query $q$, if there is a
point $p \in P$ with $\operatorname{dist}(q,p) \le r$, the answer must be `some p'` for a
point $p' \in P$ with $\operatorname{dist}(q,p') \le cr$. Both boundaries are included.
If there is no such witness (in particular if $P$ is empty), `none` or any point of $P$ is
allowed. Under the promise, `none` is a failure and a point outside radius $cr$ is not a
valid answer. This condition applies to each response, including an outcome of a randomized
query, without specifying its probability.

This is the query condition in Har-Peled, Indyk and Motwani, *Approximate Nearest Neighbor:
Towards Removing the Curse of Dimensionality*, Definition 1.2 (p. 327). -/
def IsApproximateNearNeighborResponse (P : Finset X) (r : Set.Ioi (0 : ℝ)) (c : Set.Ioi (1 : ℝ))
    (q : X) (answer : Option ↥P) : Prop :=
  (∃ p ∈ P, dist q p ≤ (r : ℝ)) →
    ∃ p : ↥P, answer = some p ∧ dist q (p : X) ≤ (c : ℝ) * (r : ℝ)

/-- **Validity of a returned point.** A returned point of $P$ must be at distance at most
$cr$ if the query has a point of $P$ at distance at most $r$. Without such a witness the
returned point is unrestricted within $P$. -/
theorem isApproximateNearNeighborResponse_some_iff {P : Finset X}
    (r : Set.Ioi (0 : ℝ)) (c : Set.Ioi (1 : ℝ)) (q : X) (p : ↥P) :
    IsApproximateNearNeighborResponse P r c q (some p) ↔
      ((∃ x ∈ P, dist q x ≤ (r : ℝ)) → dist q (p : X) ≤ (c : ℝ) * (r : ℝ)) := by
  simp [IsApproximateNearNeighborResponse]

/-- **Failure when no point is returned.** For a `none` response, the query fails exactly
when a point of $P$ is at distance at most $r$ from it. This characterizes the no-answer
failure event for a fixed outcome of a randomized index as well. -/
theorem not_isApproximateNearNeighborResponse_none_iff (P : Finset X)
    (r : Set.Ioi (0 : ℝ)) (c : Set.Ioi (1 : ℝ)) (q : X) :
    ¬ IsApproximateNearNeighborResponse P r c q none ↔ ∃ p ∈ P, dist q p ≤ (r : ℝ) := by
  simp [IsApproximateNearNeighborResponse]

end Cslib.Algorithms.Lean
