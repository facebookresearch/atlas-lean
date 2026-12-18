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

States the polynomial equivalence between Cutting Planes (CP) and facelike Stabbing Planes (SP)
over finite systems of integer linear inequalities in the unit cube $[0, 1]^n$.

## References

* [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
  *On the Power and Limitations of Branch and Cut*][fleming2021branchandcut]
* [N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, and A. Wigderson,
  *On the Power and Limitations of Branch and Cut* (arXiv:2102.05019v2)][fleming2021branchandcutv2]
-/

@[expose] public section

namespace MathlibExt.Logic.CuttingPlanes

open MathlibExt.Logic.StabbingPlanesProofSystemWanted

/-- **Cutting planes equal facelike stabbing planes.** The proof systems Cutting Planes (CP) and
facelike Stabbing Planes (SP) over finite systems of integer linear inequalities in $[0, 1]^n$ are
polynomially equivalent in proof size.

For any $n \in \mathbb{N}$ and any finite system $F$ of integer linear inequalities
$a \cdot x \ge b$ in $n$ variables, let $P_F \subseteq [0, 1]^n$ be the polytope cut out by $F$
together with the box inequalities $0 \le x_i \le 1$. A Cutting Planes refutation of $F$ is a
finite sequence $\pi$ of integer linear inequalities ending in $0 \cdot x \ge 1$, where each line
is in $F$, is a box axiom $x_i \ge 0$ or $-x_i \ge -1$, is a nonnegative integer linear
combination of two earlier lines, or is obtained from an earlier line $a_0 \cdot x \ge b_0$ by
dividing $a_0$ by a strictly positive integer $d$ dividing every entry of $a_0$ and rounding the
right-hand side up to $\lceil b_0 / d \rceil$; its size is the number of lines $|\pi|$. A
Stabbing Planes refutation of $F$ is a binary tree $T$ rooted at $F$ whose internal nodes branch
on integer queries $(a \cdot x \le b - 1,\ a \cdot x \ge b)$ and whose leaves carry nonnegative
real linear combinations of the box inequalities and path inequalities yielding $0 \ge 1$; its
size $|T|$ is the number of tree nodes. Such a refutation is facelike if at every internal node
with polytope $P$, at least one of $P \cap \{x \in \mathbb{R}^n : a \cdot x \le b - 1\}$ and
$P \cap \{x \in \mathbb{R}^n : a \cdot x \ge b\}$ is an exposed subset of $P$ (empty, or the set
of maximizers on $P$ of a continuous linear functional, i.e., a face of $P$).

The statement asserts two polynomial simulations with natural-coefficient polynomials:

1. There exists a polynomial $p_1 \in \mathbb{N}[X]$ such that for every $n \in \mathbb{N}$, every
   finite system $F$ in $n$ variables, and every Cutting Planes refutation $\pi$ of $F$, there is a
   facelike Stabbing Planes refutation $T$ of $F$ with $|T| \le p_1(|\pi|)$.
2. There exists a polynomial $p_2 \in \mathbb{N}[X]$ such that for every $n \in \mathbb{N}$, every
   finite system $F$ in $n$ variables, and every facelike Stabbing Planes refutation $T$ of $F$,
   there is a Cutting Planes refutation $\pi$ of $F$ with $|\pi| \le p_2(n + |T|)$.

The universal quantifiers cover all $n \in \mathbb{N}$ (including $n = 0$) and all finite systems
$F$ (including $F = \emptyset$ and systems with integer solutions in $[0, 1]^n$, for which both
implications hold vacuously by soundness). In the second direction the polynomial takes $n + |T|$
because a single-node Stabbing Planes leaf certificate may combine all $n$ box inequalities at
once, whereas each Cutting Planes linear combination combines two lines.

Departures from the source: (a) size measure: the source measures a Stabbing Planes refutation by
the bit-length of its encoding (CCC 2021, §2, p. 6:9; arXiv:2102.05019v2, §2, p. 8) and a Cutting
Planes proof by its number of lines; here $|T|$ is the number of tree nodes and the bound in the
second direction depends on $n + |T|$, both derived here from the source's query-counting proofs
(CCC 2021, Lemma 12: $O(n)$ Cutting Planes lines per pathlike query, and Lemma 14;
arXiv:2102.05019v2, Lemmas 3.4 and 3.6); (b) setting: the source states Theorem 1 for arbitrary
systems of integer linear inequalities without box axioms in Cutting Planes (CCC 2021, §1,
p. 6:2; arXiv:2102.05019v2, §1, p. 1), whereas here every system is read inside $[0, 1]^n$ with
the box inequalities $0 \le x_i \le 1$ available to both systems, matching the unit-cube Stabbing
Planes model.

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
