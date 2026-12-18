/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.TutteMatrix
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Tutte's matrix theorem and Lovász's randomized matching test

For a simple graph on `Fin n` and a field `F`, the determinant of the Tutte matrix
`SimpleGraph.tutteMatrix F G` is a nonzero polynomial exactly when the graph has a perfect
matching. Substituting values from a nonempty finite set `S ⊆ F` for its indeterminates gives a
test with one-sided error: without a perfect matching every evaluated determinant is zero, and
with one the proportion of assignments from `S` at which the evaluated determinant vanishes is at
most `n / |S|`.

## References

* [A. Gupta, *Graph Matchings III: Algebraic Algorithms*, lecture notes for CMU 15-850
  (Fall 2020), ch. 8 (Theorem 8.3, p. 102; Proposition 8.7, Algorithm 10 and Lemma 8.8, p. 104;
  Definition 8.9 and Theorem 8.11, pp. 105–106)][gupta2020algebraicmatchings]
* [A. Gupta (lecturer), D. Kurokawa (scribe), *Matrix-based Algorithms for Matchings via
  Polynomial Identity Testing*, CMU 15-859E (Spring 2015), Lecture 11 (Theorem 11.1, p. 1;
  Theorem 11.3 and Algorithm 2, p. 3)][gupta2015matrixmatchings]
-/

@[expose] public section

namespace SimpleGraph

open scoped Classical in
/-- **Tutte's matrix theorem and Lovász's randomized matching test.** Let `G` be a simple
graph on the vertex set $\{0, \dots, n-1\}$, let $F$ be a field, and let $T_G$ be the Tutte
matrix of `G` over $F$, with one indeterminate $x_{ij}$ for each pair $i < j$ of vertices, so
$N = n(n-1)/2$ indeterminates in all. For an assignment $w$ of values in $F$ to the
indeterminates, let $T_G(w)$ be the matrix over $F$ obtained by substituting $w$ into $T_G$.
Then:

1. $\det T_G \ne 0$ as a polynomial over $F$ if and only if `G` has a perfect matching.
2. If `G` has no perfect matching, then $\det T_G(w) = 0$ for every assignment $w$.
3. If `G` has a perfect matching, then for every finite set $S \subseteq F$, with $Z$ the number
   of assignments $w \in S^N$ such that $\det T_G(w) = 0$, we have $Z / |S|^N \le n / |S|$,
   computed in the nonnegative rationals, where division by zero gives zero. For nonempty $S$,
   $Z / |S|^N$ is the probability that $\det T_G(w) = 0$ when the values of $w$ are drawn
   independently and uniformly from $S$.

Source: [A. Gupta, *Graph Matchings III: Algebraic Algorithms* (Theorem 8.11, pp. 105–106, for
part 1; Theorem 8.3, p. 102, for a polynomial of total degree at most $n$, as in Lemma 8.8 and
its proof, p. 104, and the remark after Theorem 8.11, p. 106, for parts 2 and
3)][gupta2020algebraicmatchings]; [A. Gupta (lecturer), D. Kurokawa (scribe), *Matrix-based
Algorithms for Matchings via Polynomial Identity Testing* (Theorem 11.1, p. 1; Theorem 11.3,
Algorithm 2 and the error bound $n / |S|$ after it, p. 3)][gupta2015matrixmatchings]. -/
theorem_wanted det_tutteMatrix_ne_zero_iff_and_singular_card_le {n : ℕ} (F : Type*) [Field F]
    (G : SimpleGraph (Fin n)) :
    ((tutteMatrix F G).det ≠ 0 ↔ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      ((¬ ∃ M : G.Subgraph, M.IsPerfectMatching) →
        ∀ w : {p : Fin n × Fin n // p.1 < p.2} → F,
          ((tutteMatrix F G).map (MvPolynomial.eval w)).det = 0) ∧
      ((∃ M : G.Subgraph, M.IsPerfectMatching) → ∀ S : Finset F,
        ((((Fintype.piFinset fun _ : {p : Fin n × Fin n // p.1 < p.2} ↦ S).filter fun w ↦
            ((tutteMatrix F G).map (MvPolynomial.eval w)).det = 0).card : ℚ≥0) /
          ((S.card : ℚ≥0) ^ Fintype.card {p : Fin n × Fin n // p.1 < p.2})) ≤
          (n : ℚ≥0) / S.card)

end SimpleGraph
