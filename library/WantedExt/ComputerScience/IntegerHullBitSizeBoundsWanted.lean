/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LinearLoop.IntegerHullBitSize

/-!
# Bit-size bounds for integer hulls

For a rational polyhedron $P \subseteq \mathbb{Q}^n$ with $n \ge 1$, this module states, as a
wanted theorem, that the facet size and the vertex size of $P$ bound each other up to the factor
$4n^2$ (the facet size is bounded by the vertex size only when $P$ is nonempty), and that the
vertex size and the facet size of the integer hull $P_I$ are at most $6n^3$ and $24n^5$ times the
facet size of $P$. Rational polyhedra, integer hulls, bit sizes and facet and vertex sizes are
those of `CSLibExt.Foundations.Semantics.LinearLoop.IntegerHullBitSize`.

## References

* [A. M. Ben-Amram and S. Genaim, *Ranking Functions for Linear-Constraint Loops*,
  arXiv:1208.4041v4 (§2.1, Theorems 2.7 and 2.8, p. 7)][benamram2025ranking]
* [A. Schrijver, *Theory of Linear and Integer Programming* (§2.1; Theorem 10.2, p. 121;
  Corollaries 17.1a and 17.1b, p. 238)][schrijver1986tlip] (not read; unverified)
* [R. M. Karp and C. H. Papadimitriou, *On linear characterizations of combinatorial
  optimization problems*][karp1980linear] (not read; unverified)
-/

namespace Cslib.Semantics.LinearLoop

/-- **Bit-size bounds for integer hulls.** Let $n \ge 1$ be a natural number and let
$P \subseteq \mathbb{Q}^n$ be a rational polyhedron: the solution set of a finite system
$A x \le b$ of linear inequalities with rational coefficients, where a system with no inequality
has all of $\mathbb{Q}^n$ as its solution set. The integer hull $Q_I$ of a set
$Q \subseteq \mathbb{Q}^n$ is the convex hull over $\mathbb{Q}$ of those points of $Q$ whose
coordinates are all integers, and a rational polyhedron $Q$ is an integer polyhedron when
$Q = Q_I$.

Sizes are counted in bits. An integer $z$ has size $1 + \lceil \log_2(|z| + 1) \rceil$; a
rational number that is not an integer, written $p / q$ in lowest terms with $q \ge 2$, has size
$1 + \lceil \log_2(|p| + 1) \rceil + \lceil \log_2(q + 1) \rceil$; a vector of $\mathbb{Q}^n$
has size $n + s_1 + \dots + s_n$, where $s_i$ is the size of its $i$-th entry; and an inequality
$a \cdot x \le c$, with $a \in \mathbb{Q}^n$ and $c \in \mathbb{Q}$, has size $1$ plus the size
of $c$ plus the size of $a$. For a set $Q \subseteq \mathbb{Q}^n$, the facet size $\|Q\|_f$ is
the least $\varphi \ge n$ such that $Q$ is the solution set of a finite system of rational linear
inequalities each of size at most $\varphi$. The vertex size $\|Q\|_v$ is the least $\psi \ge n$
such that $Q = \operatorname{conv}\{x_1, \dots, x_k\} + \operatorname{cone}\{y_1, \dots, y_l\}$,
the set of all sums of a rational convex combination of the $x_i$ and a nonnegative rational
combination of the $y_j$, for vectors $x_i$ and $y_j$ of $\mathbb{Q}^n$ of size at most $\psi$,
which must be integer vectors when $Q$ is an integer polyhedron; with $k = 0$ this set is empty.
Each size is $0$ when no such bound exists.

Then

$$\|P\|_v \le 4 n^2 \|P\|_f;$$

if $P$ is nonempty, then

$$\|P\|_f \le 4 n^2 \|P\|_v;$$

and the integer hull of $P$ satisfies

$$\|P_I\|_v \le 6 n^3 \|P\|_f \quad \text{and} \quad \|P_I\|_f \le 24 n^5 \|P\|_f.$$

Only the second bound assumes that $P$ is nonempty: the other three also cover $P = \emptyset$
and an empty $P_I$.

Source claims: Ben-Amram and Genaim (§2.1, p. 7) state their Theorems 2.7 and 2.8, which give
these four bounds, for every rational polyhedron $P \subseteq \mathbb{Q}^n$: with no assumption
that $n \ge 1$ and, in the bound of the facet size by the vertex size, no assumption that $P$ is
nonempty.

Sources:
- [A. M. Ben-Amram and S. Genaim, *Ranking Functions for Linear-Constraint Loops*,
  arXiv:1208.4041v4 (§2.1: rational polyhedra, integer hulls and generator representations,
  pp. 4–5; bit sizes, facet and vertex sizes, and Theorems 2.7 and 2.8,
  p. 7)][benamram2025ranking]. The source gives the size of an integer, of a vector and of an
  inequality, and none for a rational number that is not an integer. The source does not prove
  the two theorems: it states them as results of Schrijver's book (Theorem 10.2, p. 121, and
  Corollaries 17.1a and 17.1b, p. 238), adding that Schrijver cites Karp and Papadimitriou.
- [A. Schrijver, *Theory of Linear and Integer Programming* (§2.1; Theorem 10.2, p. 121;
  Corollaries 17.1a and 17.1b, p. 238)][schrijver1986tlip] (not read; unverified), for the bit
  sizes, that of a rational number that is not an integer included, and for the two theorems.
- [R. M. Karp and C. H. Papadimitriou, *On linear characterizations of combinatorial
  optimization problems*, 21st Annual Symposium on Foundations of Computer Science (1980),
  pp. 1–9][karp1980linear] (not read; unverified), whom Schrijver cites according to Ben-Amram
  and Genaim. -/
public theorem_wanted vertexSize_le_and_facetSize_le_and_integerHull_sizes_le {n : ℕ}
    (hn : 1 ≤ n) (P : Set (Fin n → ℚ)) (hP : IsRationalPolyhedron P) :
    vertexSize P ≤ 4 * n ^ 2 * facetSize P ∧
    (P.Nonempty → facetSize P ≤ 4 * n ^ 2 * vertexSize P) ∧
    vertexSize (integerHull P) ≤ 6 * n ^ 3 * facetSize P ∧
    facetSize (integerHull P) ≤ 24 * n ^ 5 * facetSize P

end Cslib.Semantics.LinearLoop
