/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MathlibExt.Logic.CuttingPlanes

/-!
# Cutting planes equal facelike stabbing planes

States the two-way polynomial simulation between Cutting Planes (CP) and facelike Stabbing Planes
(SP) over finite systems of integer linear inequalities in the unit cube $[0, 1]^n$: SP tree-node
count is bounded by a polynomial in CP line count alone, while CP line count is bounded by a
polynomial in the dimension $n$ and the SP tree-node count together.

## References

* [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
  *On the Power and Limitations of Branch and Cut*][fleming2021branchandcut]
* [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
  *On the Power and Limitations of Branch and Cut* (arXiv:2102.05019v2)][fleming2021branchandcutv2]
-/

@[expose] public section

namespace MathlibExt.Logic.CuttingPlanes

open MathlibExt.Logic.StabbingPlanesProofSystemWanted

/-- **Cutting planes equal facelike stabbing planes.** Over finite systems of integer linear
inequalities in the unit cube $[0, 1]^n$, Cutting Planes (CP) and facelike Stabbing Planes (SP)
simulate each other with two distinct polynomial size bounds: the SP tree-node count $|T|$ is
bounded by a polynomial in the CP line count $|\pi|$ alone, whereas the CP line count $|\pi|$ is
bounded by a polynomial in the dimension $n$ and the SP tree-node count $|T|$ together.

For any $n \in \mathbb{N}$ and any finite system $F$ of integer linear inequalities
$a \cdot x \ge b$ in $n$ variables, let $P_F \subseteq [0, 1]^n$ be the polytope cut out by $F$
together with the box inequalities $0 \le x_i \le 1$. A Cutting Planes refutation of $F$ is a
finite sequence $\pi$ of integer linear inequalities ending in $0 \cdot x \ge 1$, where each line
is in $F$, is a box axiom $x_i \ge 0$ or $-x_i \ge -1$, is a nonnegative integer linear
combination of two earlier lines, or is obtained from an earlier line $a_0 \cdot x \ge b_0$ by
dividing $a_0$ by a strictly positive integer $d$ dividing every entry of $a_0$ and rounding the
right-hand side up to $\lceil b_0 / d \rceil$; its size is the number of lines $|\pi|$. A
Stabbing Planes refutation of $F$ is a binary tree $T$ rooted at $F$ whose internal nodes branch
on integer queries $(a \cdot x \le b - 1,\ a \cdot x \ge b)$ and at each of whose leaves there
exists a nonnegative real linear combination of the box inequalities $0 \le x_i \le 1$, the input
inequalities in $F$, and the path inequalities yielding $0 \ge 1$ (the tree stores the inequality
sets and queries, not the multipliers); its size $|T|$ is the number of tree nodes. Such a
refutation is facelike if at every internal node with polytope $P$, at least one of
$P \cap \{x \in \mathbb{R}^n : a \cdot x \le b - 1\}$ and
$P \cap \{x \in \mathbb{R}^n : a \cdot x \ge b\}$ is an exposed subset of $P$ (empty, or the set
of maximizers on $P$ of a continuous linear functional, i.e., a face of $P$).

The statement asserts two separate polynomial simulations with natural-coefficient polynomials:

1. There exists a polynomial $p_1 \in \mathbb{N}[X]$ such that for every $n \in \mathbb{N}$, every
   finite system $F$ in $n$ variables, and every Cutting Planes refutation $\pi$ of $F$, there is a
   facelike Stabbing Planes refutation $T$ of $F$ with $|T| \le p_1(|\pi|)$.
2. There exists a polynomial $p_2 \in \mathbb{N}[X]$ such that for every $n \in \mathbb{N}$, every
   finite system $F$ in $n$ variables, and every facelike Stabbing Planes refutation $T$ of $F$,
   there is a Cutting Planes refutation $\pi$ of $F$ with $|\pi| \le p_2(n + |T|)$.

The universal quantifiers cover all $n \in \mathbb{N}$ (including $n = 0$) and all finite systems
$F$ (including $F = \emptyset$ and systems with integer solutions in $[0, 1]^n$, for which both
implications hold vacuously by soundness). In the second direction the polynomial takes $n + |T|$
rather than $|T|$ alone because a single-node Stabbing Planes leaf certificate may combine all $n$
box inequalities at once, whereas each binary Cutting Planes linear combination combines two lines.

Departures from the source: the source does not state this exact built-in-box, node-count variant
verbatim. (a) Polytope convention: the source defines Cutting Planes and Stabbing Planes for
general polytopes presented as finite lists of integer linear inequalities without built-in box
axioms in Cutting Planes (CCC 2021, §1, p. 6:2, §2, pp. 6:8–6:9; arXiv:2102.05019v2, §1, p. 1,
§2, pp. 7–8), adding $0 \le x_i \le 1$ explicitly only for CNF translations; here every system
$F$ is read inside the unit cube $[0, 1]^n$ with the box inequalities $0 \le x_i \le 1$ built into
both systems, matching the unit-cube Stabbing Planes model. (b) Size measure: the source measures
a Stabbing Planes refutation by the bit-length needed to encode the entire proof tree (CCC 2021,
§2, p. 6:9; arXiv:2102.05019v2, §2, p. 8) and a Cutting Planes proof by its number of lines
(CCC 2021, §2, p. 6:9; arXiv:2102.05019v2, §2, p. 8); here $|T|$ is the number of tree nodes
(without leaf multipliers or coefficient bit-lengths) and the SP-to-CP bound depends on both $n$
and $|T|$, matching the source's $O(n)$ Cutting Planes lines per pathlike query (CCC 2021, §2,
p. 6:8, and §3.1, Lemmas 12 and 14, pp. 6:10–6:12; arXiv:2102.05019v2, §2, p. 7, and §3.1,
Lemmas 3.4 and 3.6, pp. 9–11).

Source: [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
*On the Power and Limitations of Branch and Cut* (§1.1, Theorem 1, p. 6:4; §2, pp. 6:8–6:9; §3.1,
Theorem 8 and Definition 9, p. 6:10; Lemmas 11–14, pp. 6:10–6:12)][fleming2021branchandcut];
[arXiv:2102.05019v2 (§1.1, Theorem 1.1, p. 3; §2, pp. 7–8; §3.1, Definition 3.1, p. 9;
Lemmas 3.3–3.6, pp. 9–11)][fleming2021branchandcutv2]. -/
public theorem_wanted cuttingPlanes_polyEquiv_facelikeStabbingPlanes :
    (∃ p : Polynomial ℕ, ∀ (n : ℕ) (F : Finset ((Fin n → ℤ) × ℤ))
        (π : List ((Fin n → ℤ) × ℤ)),
        IsCuttingPlanesRefutation F π →
        ∃ T : SPTree n, IsFacelikeSPRefutation n F T ∧
          (stabbing_planes_refutation n F).1.2.1 T ≤ p.eval π.length) ∧
    (∃ p : Polynomial ℕ, ∀ (n : ℕ) (F : Finset ((Fin n → ℤ) × ℤ))
        (T : SPTree n),
        IsFacelikeSPRefutation n F T →
        ∃ π : List ((Fin n → ℤ) × ℤ), IsCuttingPlanesRefutation F π ∧
          π.length ≤ p.eval (n + (stabbing_planes_refutation n F).1.2.1 T))

end MathlibExt.Logic.CuttingPlanes
