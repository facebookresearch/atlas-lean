/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.WangTiles
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.Combinatorics.Digraph.DirectedCayley
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Range

/-!
# Domino snake problems on groups

Let `G` be a group and `S` a finite subset of `G` (in the source, a finite generating set). A
tileset graph `Γ = (A, B)` for `(G, S)` is a finite set `A` of tiles with a set `B` of edges
`(a, a', s)` labeled by `s ∈ S ∪ S⁻¹`, closed under `(a, a', s) ↦ (a', a, s⁻¹)`. A `Γ`-snake is
an injective map `ω` from `ℤ`, `ℕ` or an interval of integers to `G` whose consecutive values
differ by an element of `S ∪ S⁻¹`, with a tile `ζ i` at each `ω i`, consecutive tiles being joined
by an edge labeled by the step `(ω i)⁻¹ * ω (i + 1)`. A `Γ`-ouroboros is a correctly tiled
simple cycle of length at least `3`.

This file defines these objects; the infinite snake, ouroboros and snake reachability problems
and their seeded variants, for a tileset graph and on instance codes, in which a tileset graph is
a list of edges and the elements `p` and `q` of snake reachability are words over `S ∪ S⁻¹`; and
Wang tiles for `(G, S)` (`GroupWangTile`), whose sides are indexed by `S ∪ S⁻¹`, with their
snakes. It proves that a set of Wang tiles is a tileset graph with the same snakes
(`TilesetGraph.isSnake_ofWangTiles_iff`), that a tileset graph is the image of a set of Wang
tiles when `S` is nonempty and has no element of order `2`
(`TilesetGraph.exists_wangTiles_isSnake_iff`), and that for the standard generators of `ℤ²` the
Wang tiles are the classical ones of `Cslib.Decidability.WangTile`. The source states the second
passage for every `(G, S)`; the tests of this module show that neither hypothesis can be dropped.

## References

* Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of
  Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
  pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
  used: Section 3 (Definitions 3 to 5) and Appendix B (Definition 9, Lemmas 4 and 5).
-/

@[expose] public section

namespace Cslib.Decidability.DominoSnake

open scoped Pointwise
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

variable {G : Type*} [Group G]

/-! ### Tileset graphs, snakes and ouroboros -/

/-- **Tileset graph.** Let $G$ be a group and $S$ a finite subset of $G$. A *tileset graph*
$\Gamma = (A, B)$ for $(G, S)$ on a finite set $A$ of tiles is a set
$B \subseteq A \times A \times G$ of edges $(a, a', s)$, from $a$ to $a'$ with label $s$, such
that

* $s \in S \cup S^{-1}$ for every $(a, a', s) \in B$, and
* $(a', a, s^{-1}) \in B$ whenever $(a, a', s) \in B$.

As $A$ and $S$ are finite, $\Gamma$ is a finite multigraph. The source takes $S$ to be a finite
generating set of $G$; the definition does not use that $S$ generates $G$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 3. -/
structure TilesetGraph (S : Finset G) (A : Type*) [Finite A] where
  /-- The edges: $(a, a', s) \in B$ is an edge from $a$ to $a'$ labeled $s$. -/
  edges : Set (A × A × G)
  /-- Every label lies in $S \cup S^{-1}$. -/
  label_mem : ∀ a a' s, (a, a', s) ∈ edges → s ∈ (S : Set G) ∪ (S : Set G)⁻¹
  /-- If $(a, a', s) \in B$, then $(a', a, s^{-1}) \in B$. -/
  symm : ∀ a a' s, (a, a', s) ∈ edges → (a', a, s⁻¹) ∈ edges

/-- **Snake domains.** A snake is indexed by the integers $\mathbb Z$, by the natural numbers
$\mathbb N$, taken as the integers $i \ge 0$, or by an interval of integers
$[m, n] = \{i \in \mathbb Z : m \le i \le n\}$ with $m, n \in \mathbb Z$, which is empty when
$n < m$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the domains $I$ of Definition 4). -/
inductive SnakeDomain where
  /-- The integers $\mathbb Z$. -/
  | int
  /-- The natural numbers $\mathbb N$, as the integers $i \ge 0$. -/
  | nat
  /-- The interval $[m, n] = \{i \in \mathbb Z : m \le i \le n\}$. -/
  | interval (m n : ℤ)

namespace SnakeDomain

/-- **Index set of a snake domain.** The set $I \subseteq \mathbb Z$ of indices of a snake domain:
$I = \mathbb Z$ for $\mathbb Z$, $I = \{i \in \mathbb Z : i \ge 0\}$ for $\mathbb N$, and
$I = \{i \in \mathbb Z : m \le i \le n\}$ for the interval $[m, n]$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the domains $I$ of Definition 4). -/
def carrier : SnakeDomain → Set ℤ
  | int => Set.univ
  | nat => Set.Ici 0
  | interval m n => Set.Icc m n

/- `0` is an index of `ℤ`. -/
theorem zero_mem_carrier_int : (0 : ℤ) ∈ int.carrier :=
  Set.mem_univ 0

/- `0` is an index of `[0, n]`. -/
theorem zero_mem_carrier_interval (n : ℕ) : (0 : ℤ) ∈ (interval 0 n).carrier :=
  Set.left_mem_Icc.2 (Int.natCast_nonneg n)

/- `n` is an index of `[0, n]`. -/
theorem natCast_mem_carrier_interval (n : ℕ) : (n : ℤ) ∈ (interval 0 n).carrier :=
  Set.right_mem_Icc.2 (Int.natCast_nonneg n)

end SnakeDomain

variable {S : Finset G} {A : Type*} [Finite A]

/-- **$\Gamma$-snake.** Let $\Gamma = (A, B)$ be a tileset graph for $(G, S)$ and $I$ the index
set of a snake domain ($\mathbb Z$, $\mathbb N$ or an interval of integers). A pair
$(\omega, \zeta)$ of maps $\omega : I \to G$, the *skeleton*, and $\zeta : I \to A$, the
*scales*, is a *$\Gamma$-snake* when $\omega$ is injective and, for all consecutive
$i, i + 1 \in I$,

* $\omega(i) \to \omega(i + 1)$ is an arc of the Cayley digraph $X(G, S \cup S^{-1})$, that is,
  $\omega(i)^{-1}\omega(i + 1) \in S \cup S^{-1}$, and
* $(\zeta(i), \zeta(i + 1), \omega(i)^{-1}\omega(i + 1)) \in B$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 4. -/
structure TilesetGraph.IsSnake (Γ : TilesetGraph S A) (I : SnakeDomain) (ω : I.carrier → G)
    (ζ : I.carrier → A) : Prop where
  /-- The skeleton is injective. -/
  injective : Function.Injective ω
  /-- Consecutive values of the skeleton are joined by an arc of $X(G, S \cup S^{-1})$. -/
  adj : ∀ i j : I.carrier, (j : ℤ) = (i : ℤ) + 1 →
    (MetaMathlibExt.directedCayleyGraph ((S : Set G) ∪ (S : Set G)⁻¹)).Adj (ω i) (ω j)
  /-- Consecutive scales are joined by an edge labeled by the step of the skeleton. -/
  edge_mem : ∀ i j : I.carrier, (j : ℤ) = (i : ℤ) + 1 → (ζ i, ζ j, (ω i)⁻¹ * ω j) ∈ Γ.edges

/-- **$\Gamma$-ouroboros.** Let $\Gamma = (A, B)$ be a tileset graph for $(G, S)$ and
$n \in \mathbb N$. A pair $(\omega, \zeta)$ of maps $\omega : [0, n] \to G$ and
$\zeta : [0, n] \to A$, where $[0, n] = \{i \in \mathbb Z : 0 \le i \le n\}$, is a
*$\Gamma$-ouroboros* of length $n$ when

* $n \ge 3$;
* $\omega$ is injective on $[0, n - 1]$;
* $\omega(0) = \omega(n)$ and $\zeta(0) = \zeta(n)$; and
* for all $0 \le i < n$, $\omega(i) \to \omega(i + 1)$ is an arc of the Cayley digraph
  $X(G, S \cup S^{-1})$, that is, $\omega(i)^{-1}\omega(i + 1) \in S \cup S^{-1}$, and
  $(\zeta(i), \zeta(i + 1), \omega(i)^{-1}\omega(i + 1)) \in B$.

It is a correctly tiled simple cycle of $n \ge 3$ vertices of the Cayley graph, with one tile at
each vertex. The source defines a $\Gamma$-ouroboros as a $\Gamma$-snake on $[0, n]$ with
$n \ge 2$ that is injective except for $\omega(0) = \omega(n)$, which it calls a well-tiled
simple non-trivial cycle; the conditions $n \ge 3$ and $\zeta(0) = \zeta(n)$ make it one.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the $\Gamma$-ouroboros, defined after Definition 4). -/
structure TilesetGraph.IsOuroboros (Γ : TilesetGraph S A) (n : ℕ)
    (ω : (SnakeDomain.interval 0 n).carrier → G) (ζ : (SnakeDomain.interval 0 n).carrier → A) :
    Prop where
  /-- The length is at least $3$. -/
  three_le : 3 ≤ n
  /-- The skeleton is injective on $[0, n - 1]$. -/
  injOn : Set.InjOn ω {i | (i : ℤ) ≤ (n : ℤ) - 1}
  /-- $\omega(0) = \omega(n)$. -/
  skeleton_eq : ω ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩ =
    ω ⟨n, SnakeDomain.natCast_mem_carrier_interval n⟩
  /-- $\zeta(0) = \zeta(n)$. -/
  scales_eq : ζ ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩ =
    ζ ⟨n, SnakeDomain.natCast_mem_carrier_interval n⟩
  /-- Consecutive values of the skeleton are joined by an arc of $X(G, S \cup S^{-1})$. -/
  adj : ∀ i j : (SnakeDomain.interval 0 n).carrier, (j : ℤ) = (i : ℤ) + 1 →
    (MetaMathlibExt.directedCayleyGraph ((S : Set G) ∪ (S : Set G)⁻¹)).Adj (ω i) (ω j)
  /-- Consecutive scales are joined by an edge labeled by the step of the skeleton. -/
  edge_mem : ∀ i j : (SnakeDomain.interval 0 n).carrier, (j : ℤ) = (i : ℤ) + 1 →
    (ζ i, ζ j, (ω i)⁻¹ * ω j) ∈ Γ.edges

/-! ### The problems -/

/-- **Infinite snake problem.** For fixed $(G, S)$, the infinite snake problem asks, given a
tileset graph $\Gamma$ for $(G, S)$, whether a bi-infinite $\Gamma$-snake exists, that is, a
$\Gamma$-snake indexed by $\mathbb Z$. This predicate holds of $\Gamma$ exactly when one exists.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 5. -/
def InfiniteSnakeProblem (Γ : TilesetGraph S A) : Prop :=
  ∃ (ω : SnakeDomain.int.carrier → G) (ζ : SnakeDomain.int.carrier → A), Γ.IsSnake .int ω ζ

/-- **Seeded infinite snake problem.** For fixed $(G, S)$, the seeded infinite snake problem
asks, given a tileset graph $\Gamma = (A, B)$ for $(G, S)$ and a tile $a_0 \in A$, whether there
is a $\Gamma$-snake $(\omega, \zeta)$ indexed by $\mathbb Z$ with $\zeta(0) = a_0$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the seeded variants, after Definition 5). -/
def SeededInfiniteSnakeProblem (Γ : TilesetGraph S A) (a₀ : A) : Prop :=
  ∃ (ω : SnakeDomain.int.carrier → G) (ζ : SnakeDomain.int.carrier → A),
    Γ.IsSnake .int ω ζ ∧ ζ ⟨0, SnakeDomain.zero_mem_carrier_int⟩ = a₀

/-- **Ouroboros problem.** For fixed $(G, S)$, the ouroboros problem asks, given a tileset graph
$\Gamma$ for $(G, S)$, whether a $\Gamma$-ouroboros exists, that is, a $\Gamma$-ouroboros of some
length $n \ge 3$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 5. -/
def OuroborosProblem (Γ : TilesetGraph S A) : Prop :=
  ∃ (n : ℕ) (ω : (SnakeDomain.interval 0 n).carrier → G)
    (ζ : (SnakeDomain.interval 0 n).carrier → A), Γ.IsOuroboros n ω ζ

/-- **Seeded ouroboros problem.** For fixed $(G, S)$, the seeded ouroboros problem asks, given a
tileset graph $\Gamma = (A, B)$ for $(G, S)$ and a tile $a_0 \in A$, whether there is a
$\Gamma$-ouroboros $(\omega, \zeta)$, of some length $n \ge 3$, with $\zeta(0) = a_0$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the seeded variants, after Definition 5). -/
def SeededOuroborosProblem (Γ : TilesetGraph S A) (a₀ : A) : Prop :=
  ∃ (n : ℕ) (ω : (SnakeDomain.interval 0 n).carrier → G)
    (ζ : (SnakeDomain.interval 0 n).carrier → A),
    Γ.IsOuroboros n ω ζ ∧ ζ ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩ = a₀

/-- **Snake reachability problem.** For fixed $(G, S)$, the snake reachability problem asks,
given a tileset graph $\Gamma$ for $(G, S)$ and elements $p, q \in G$, whether some
$\Gamma$-snake connects $p$ to $q$, that is, whether for some $n \in \mathbb N$ there is a
$\Gamma$-snake $(\omega, \zeta)$ indexed by $[0, n]$ with $\omega(0) = p$ and $\omega(n) = q$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 5, with snakes connecting two points as defined after Definition 4.
-/
def SnakeReachabilityProblem (Γ : TilesetGraph S A) (p q : G) : Prop :=
  ∃ (n : ℕ) (ω : (SnakeDomain.interval 0 n).carrier → G)
    (ζ : (SnakeDomain.interval 0 n).carrier → A), Γ.IsSnake (.interval 0 n) ω ζ ∧
    ω ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩ = p ∧
    ω ⟨n, SnakeDomain.natCast_mem_carrier_interval n⟩ = q

/-- **Seeded snake reachability problem.** For fixed $(G, S)$, the seeded snake reachability
problem asks, given a tileset graph $\Gamma = (A, B)$ for $(G, S)$, a tile $a_0 \in A$ and
elements $p, q \in G$, whether for some $n \in \mathbb N$ there is a $\Gamma$-snake
$(\omega, \zeta)$ indexed by $[0, n]$ with $\omega(0) = p$, $\omega(n) = q$ and
$\zeta(0) = a_0$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the seeded variants, after Definition 5). -/
def SeededSnakeReachabilityProblem (Γ : TilesetGraph S A) (a₀ : A) (p q : G) : Prop :=
  ∃ (n : ℕ) (ω : (SnakeDomain.interval 0 n).carrier → G)
    (ζ : (SnakeDomain.interval 0 n).carrier → A), Γ.IsSnake (.interval 0 n) ω ζ ∧
    ω ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩ = p ∧
    ω ⟨n, SnakeDomain.natCast_mem_carrier_interval n⟩ = q ∧
    ζ ⟨0, SnakeDomain.zero_mem_carrier_interval n⟩ = a₀

/-! ### Instances -/

/-- **Enumeration of $S$.** The elements $s_0, \dots, s_{d-1}$ of the finite set $S$,
$d = |S|$, numbered by a bijection from $\{0, \dots, d - 1\}$ onto $S$ fixed once and for all:
the generator of index $i$ is $s_i$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 2 (words over $S \cup S^{-1}$); the numbering of $S$ is chosen here. -/
noncomputable def generator (S : Finset G) (i : Fin S.card) : G :=
  S.equivFin.symm i

/-- **Value of a word over $S \cup S^{-1}$.** A word over $S \cup S^{-1}$ is a finite list of
letters $(i, b)$, with $i < |S|$ and $b$ a boolean; the letter $(i, b)$ stands for $s_i$ if $b$
is true and for $s_i^{-1}$ if $b$ is false, where $s_0, \dots, s_{|S|-1}$ is the enumeration
of $S$ fixed above. The value of the word $x_1 \cdots x_m$ is the product
$\bar x_1 \cdots \bar x_m \in G$ of the elements $\bar x_j$ its letters stand for; the empty word
has value $1$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 2 (words over $S \cup S^{-1}$). -/
noncomputable def wordValue (S : Finset G) (w : Word S.card) : G :=
  FreeGroup.lift (generator S) (FreeGroup.mk w)

/- The inverse of an element of `S ∪ S⁻¹` lies in `S ∪ S⁻¹`. -/
theorem inv_mem_of_mem_sides {s : G} (h : s ∈ (S : Set G) ∪ (S : Set G)⁻¹) :
    s⁻¹ ∈ (S : Set G) ∪ (S : Set G)⁻¹ := by
  rcases h with h | h
  · exact Or.inr (Set.inv_mem_inv.2 h)
  · exact Or.inl (Set.mem_inv.1 h)

/- The value of a one-letter word lies in `S ∪ S⁻¹`. -/
theorem wordValue_singleton_mem (S : Finset G) (x : Fin S.card × Bool) :
    wordValue S [x] ∈ (S : Set G) ∪ (S : Set G)⁻¹ := by
  obtain ⟨i, b⟩ := x
  have hi : generator S i ∈ (S : Set G) := (S.equivFin.symm i).2
  cases b
  · exact Or.inr (by simpa [wordValue, FreeGroup.lift_mk] using hi)
  · exact Or.inl (by simpa [wordValue, FreeGroup.lift_mk] using hi)

/-- **Codes of tileset graphs.** For $d \in \mathbb N$, a code $(k, E)$ is a number $k$ of
tiles, the tiles being $0, \dots, k - 1$, and a finite list $E$ of entries $(a, a', x)$ of numbers
$a, a'$ and a letter $x = (i, b)$ with $i < d$ and $b$ a boolean. For a finite set $S$ with
$d = |S|$ elements, $x$ is a letter over $S \cup S^{-1}$, as in the value of a word, and the
entry stands for the edge from the tile $a$ to the tile $a'$ labeled by the element $\bar x$ that
$x$ stands for, and for its mirror edge from $a'$ to $a$ labeled $\bar x^{-1}$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definitions 3 and 5, whose instances these codes write down; the coding is
chosen here. -/
abbrev TilesetGraphCode (d : ℕ) : Type :=
  ℕ × List (ℕ × ℕ × (Fin d × Bool))

namespace TilesetGraphCode

/-- **Edge set of a code.** The edge set of a code $(k, E)$ of a tileset graph for $(G, S)$ is
the set of the triples $(a, a', s) \in \{0, \dots, k - 1\}^2 \times G$ for which some entry
$(e, e', x)$ of $E$ has $(a, a', s) = (e, e', \bar x)$ or $(a, a', s) = (e', e, \bar x^{-1})$,
where $\bar x$ is the value of the one-letter word $x$. An entry that names a tile $\ge k$ gives
no edge.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definitions 3 and 5; the coding is chosen here. -/
def edgeSet (S : Finset G) (c : TilesetGraphCode S.card) : Set (Fin c.1 × Fin c.1 × G) :=
  {e | ∃ x ∈ c.2, ((e.1 : ℕ) = x.1 ∧ (e.2.1 : ℕ) = x.2.1 ∧ e.2.2 = wordValue S [x.2.2]) ∨
    ((e.1 : ℕ) = x.2.1 ∧ (e.2.1 : ℕ) = x.1 ∧ e.2.2 = (wordValue S [x.2.2])⁻¹)}

/- Every edge of a code is labeled by an element of `S ∪ S⁻¹`. -/
theorem label_mem_edgeSet (S : Finset G) (c : TilesetGraphCode S.card) :
    ∀ a a' s, (a, a', s) ∈ edgeSet S c → s ∈ (S : Set G) ∪ (S : Set G)⁻¹ := by
  rintro a a' s ⟨x, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  · exact wordValue_singleton_mem S x.2.2
  · exact inv_mem_of_mem_sides (wordValue_singleton_mem S x.2.2)

/- The edge set of a code is closed under `(a, a', s) ↦ (a', a, s⁻¹)`. -/
theorem symm_edgeSet (S : Finset G) (c : TilesetGraphCode S.card) :
    ∀ a a' s, (a, a', s) ∈ edgeSet S c → (a', a, s⁻¹) ∈ edgeSet S c := by
  rintro a a' s ⟨x, hx, ⟨h₁, h₂, rfl⟩ | ⟨h₁, h₂, rfl⟩⟩
  · exact ⟨x, hx, Or.inr ⟨h₂, h₁, rfl⟩⟩
  · exact ⟨x, hx, Or.inl ⟨h₂, h₁, inv_inv _⟩⟩

/-- **Tileset graph of a code.** The tileset graph for $(G, S)$ on the tiles $0, \dots, k - 1$
whose edges are the edge set of the code $(k, E)$: the triples $(a, a', \bar x)$ and
$(a', a, \bar x^{-1})$ for the entries $(a, a', x)$ of $E$ with $a, a' < k$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definitions 3 and 5; the coding is chosen here. -/
def toTilesetGraph (S : Finset G) (c : TilesetGraphCode S.card) : TilesetGraph S (Fin c.1) where
  edges := edgeSet S c
  label_mem := label_mem_edgeSet S c
  symm := symm_edgeSet S c

end TilesetGraphCode

/-- **Infinite snake problem on codes.** For fixed $(G, S)$, an instance of the infinite snake
problem is a code $c$ of a tileset graph. The answer at $c$ is yes when the tileset graph of $c$
admits a bi-infinite snake.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 5; the coding is chosen here. -/
def CodedInfiniteSnakeProblem (S : Finset G) (c : TilesetGraphCode S.card) : Prop :=
  InfiniteSnakeProblem (TilesetGraphCode.toTilesetGraph S c)

/-- **Seeded infinite snake problem on codes.** For fixed $(G, S)$, an instance of the seeded
infinite snake problem is a pair $(c, a_0)$ of a code $c = (k, E)$ of a tileset graph and a
number $a_0$. The answer is yes when $a_0 < k$ and the tileset graph of $c$ admits a snake
$(\omega, \zeta)$ indexed by $\mathbb Z$ with $\zeta(0) = a_0$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the seeded variants, after Definition 5); the coding is chosen here. -/
def CodedSeededInfiniteSnakeProblem (S : Finset G) (x : TilesetGraphCode S.card × ℕ) : Prop :=
  ∃ h : x.2 < x.1.1,
    SeededInfiniteSnakeProblem (TilesetGraphCode.toTilesetGraph S x.1) ⟨x.2, h⟩

/-- **Ouroboros problem on codes.** For fixed $(G, S)$, an instance of the ouroboros problem is a
code $c$ of a tileset graph. The answer at $c$ is yes when the tileset graph of $c$ admits an
ouroboros.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 5; the coding is chosen here. -/
def CodedOuroborosProblem (S : Finset G) (c : TilesetGraphCode S.card) : Prop :=
  OuroborosProblem (TilesetGraphCode.toTilesetGraph S c)

/-- **Seeded ouroboros problem on codes.** For fixed $(G, S)$, an instance of the seeded
ouroboros problem is a pair $(c, a_0)$ of a code $c = (k, E)$ of a tileset graph and a number
$a_0$. The answer is yes when $a_0 < k$ and the tileset graph of $c$ admits an ouroboros
$(\omega, \zeta)$ with $\zeta(0) = a_0$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the seeded variants, after Definition 5); the coding is chosen here. -/
def CodedSeededOuroborosProblem (S : Finset G) (x : TilesetGraphCode S.card × ℕ) : Prop :=
  ∃ h : x.2 < x.1.1, SeededOuroborosProblem (TilesetGraphCode.toTilesetGraph S x.1) ⟨x.2, h⟩

/-- **Snake reachability problem on codes.** For fixed $(G, S)$, an instance of the snake
reachability problem is a triple $(c, u, v)$ of a code $c$ of a tileset graph and words $u, v$
over $S \cup S^{-1}$. The answer is yes when some snake of the tileset graph of $c$ connects the
value $p$ of $u$ to the value $q$ of $v$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Definition 5; the coding is chosen here. -/
def CodedSnakeReachabilityProblem (S : Finset G)
    (x : TilesetGraphCode S.card × Word S.card × Word S.card) : Prop :=
  SnakeReachabilityProblem (TilesetGraphCode.toTilesetGraph S x.1) (wordValue S x.2.1)
    (wordValue S x.2.2)

/-- **Seeded snake reachability problem on codes.** For fixed $(G, S)$, an instance of the
seeded snake reachability problem is a quadruple $(c, a_0, u, v)$ of a code $c = (k, E)$ of a
tileset graph, a number $a_0$ and words $u, v$ over $S \cup S^{-1}$. The answer is yes when
$a_0 < k$ and, for some $n \in \mathbb N$, the tileset graph of $c$ has a snake
$(\omega, \zeta)$ indexed by $[0, n]$ with $\zeta(0) = a_0$, $\omega(0)$ the value of $u$ and
$\omega(n)$ the value of $v$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3 (the seeded variants, after Definition 5); the coding is chosen here. -/
def CodedSeededSnakeReachabilityProblem (S : Finset G)
    (x : TilesetGraphCode S.card × ℕ × Word S.card × Word S.card) : Prop :=
  ∃ h : x.2.1 < x.1.1, SeededSnakeReachabilityProblem (TilesetGraphCode.toTilesetGraph S x.1)
    ⟨x.2.1, h⟩ (wordValue S x.2.2.1) (wordValue S x.2.2.2)

/-! ### Wang tiles -/

/-- **Wang tile for a group.** Let $G$ be a group, $S$ a finite subset of $G$ and $C$ a set of
colors. A *Wang tile* for $(G, S)$ with colors in $C$ is a map $\theta : S \cup S^{-1} \to C$: its
sides are indexed by $S \cup S^{-1}$, and its side $s$ has the color $\theta(s)$. The source takes
$C$ finite.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B, Definition 9. -/
abbrev GroupWangTile (S : Finset G) (C : Type*) : Type _ :=
  ((S : Set G) ∪ (S : Set G)⁻¹ : Set G) → C

/-- **Matching Wang tiles.** Wang tiles $\theta$ and $\theta'$ for $(G, S)$ *match across*
$s \in G$ when $s \in S \cup S^{-1}$ and $\theta(s) = \theta'(s^{-1})$: placed at $g$ and $gs$,
they have the same color on their shared side.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B (the $\tau$-snakes, defined after Definition 9). -/
def GroupWangTile.Matches {C : Type*} (θ θ' : GroupWangTile S C) (s : G) : Prop :=
  ∃ h : s ∈ (S : Set G) ∪ (S : Set G)⁻¹, θ ⟨s, h⟩ = θ' ⟨s⁻¹, inv_mem_of_mem_sides h⟩

/- Tiles match only across an element of `S ∪ S⁻¹`. -/
theorem GroupWangTile.Matches.mem {C : Type*} {θ θ' : GroupWangTile S C} {s : G}
    (h : θ.Matches θ' s) : s ∈ (S : Set G) ∪ (S : Set G)⁻¹ :=
  h.1

/- If `θ` and `θ'` match across `s`, then `θ'` and `θ` match across `s⁻¹`. -/
theorem GroupWangTile.Matches.symm {C : Type*} {θ θ' : GroupWangTile S C} {s : G}
    (h : θ.Matches θ' s) : θ'.Matches θ s⁻¹ := by
  obtain ⟨hs, h⟩ := h
  exact ⟨inv_mem_of_mem_sides hs, h.symm.trans (congrArg θ (Subtype.ext (inv_inv s).symm))⟩

/-- **Snake of Wang tiles.** Let $\tau$ be a finite set of Wang tiles for $(G, S)$ and $I$ the
index set of a snake domain ($\mathbb Z$, $\mathbb N$ or an interval of integers). A pair
$(\omega, \zeta)$ of maps $\omega : I \to G$ and $\zeta : I \to \tau$ is a *$\tau$-snake* when
$\omega$ is injective and, for all consecutive $i, i + 1 \in I$,

* $\omega(i) \to \omega(i + 1)$ is an arc of the Cayley digraph $X(G, S \cup S^{-1})$, and
* $\zeta(i)$ and $\zeta(i + 1)$ match across $s = \omega(i)^{-1}\omega(i + 1)$, that is,
  $\zeta(i)(s) = \zeta(i + 1)(s^{-1})$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B (the $\tau$-snakes, defined after Definition 9). -/
structure IsWangSnake {C : Type*} (τ : Finset (GroupWangTile S C)) (I : SnakeDomain)
    (ω : I.carrier → G) (ζ : I.carrier → τ) : Prop where
  /-- The skeleton is injective. -/
  injective : Function.Injective ω
  /-- Consecutive values of the skeleton are joined by an arc of $X(G, S \cup S^{-1})$. -/
  adj : ∀ i j : I.carrier, (j : ℤ) = (i : ℤ) + 1 →
    (MetaMathlibExt.directedCayleyGraph ((S : Set G) ∪ (S : Set G)⁻¹)).Adj (ω i) (ω j)
  /-- Consecutive tiles match across the step of the skeleton. -/
  tiles_match : ∀ i j : I.carrier, (j : ℤ) = (i : ℤ) + 1 →
    GroupWangTile.Matches (ζ i : GroupWangTile S C) (ζ j) ((ω i)⁻¹ * ω j)

/-- **Tileset graph of a set of Wang tiles.** For a finite set $\tau$ of Wang tiles for
$(G, S)$, the tileset graph $\Gamma_\tau$ for $(G, S)$ on the tiles $\tau$ whose edges are the
triples $(\theta, \theta', s)$ such that $\theta$ and $\theta'$ match across $s$, that is,
$s \in S \cup S^{-1}$ and $\theta(s) = \theta'(s^{-1})$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B (the proof of Lemma 4). -/
def TilesetGraph.ofWangTiles {C : Type*} (τ : Finset (GroupWangTile S C)) : TilesetGraph S τ where
  edges := {e | GroupWangTile.Matches (e.1 : GroupWangTile S C) e.2.1 e.2.2}
  label_mem _ _ _ h := GroupWangTile.Matches.mem h
  symm _ _ _ h := GroupWangTile.Matches.symm h

/-- **Wang tiles give tileset graphs.** Let $G$ be a group, $S$ a finite subset of $G$ and $C$ any
set of colors. For every finite set $\tau$ of Wang tiles for $(G, S)$ with colors in $C$, let
$\Gamma_\tau$ be the tileset graph on the tiles $\tau$ whose edges are the triples
$(\theta, \theta', s)$ with $s \in S \cup S^{-1}$ and $\theta(s) = \theta'(s^{-1})$. Then the
$\Gamma_\tau$-snakes are exactly the $\tau$-snakes: for every snake domain $I$ and all maps
$\omega : I \to G$ and $\zeta : I \to \tau$, the pair $(\omega, \zeta)$ is a $\Gamma_\tau$-snake
if and only if it is a $\tau$-snake.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B, Lemma 4. The source also says that $\Gamma_\tau$ is effectively constructed
from $\tau$; the construction is the tileset graph $\Gamma_\tau$ above, and no computability
statement is made. -/
theorem TilesetGraph.isSnake_ofWangTiles_iff {C : Type*} (τ : Finset (GroupWangTile S C))
    (I : SnakeDomain) (ω : I.carrier → G) (ζ : I.carrier → τ) :
    (ofWangTiles τ).IsSnake I ω ζ ↔ IsWangSnake τ I ω ζ :=
  ⟨fun h ↦ ⟨h.injective, h.adj, h.edge_mem⟩, fun h ↦ ⟨h.injective, h.adj, h.tiles_match⟩⟩

/- The step between consecutive vertices of the Cayley digraph lies in its set of labels. -/
private theorem inv_mul_mem_of_adj {C : Set G} {x y : G}
    (h : (MetaMathlibExt.directedCayleyGraph C).Adj x y) : x⁻¹ * y ∈ C := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa using hc

section OfTilesetGraph

/-! The construction of Lemma 5 of the source. A tile of `τ_Γ` is a tile `a` of `Γ` with a
neighborhood `N`, which names for some sides `σ` an edge `(a, N σ, σ)` of `Γ`. The color of its
side `σ` is the set of `(a, σ)` and `(N σ, σ⁻¹)`, so that two tiles match across `σ` exactly when
each names the other across their shared side. -/

/-- The sides `S ∪ S⁻¹` as a type. -/
private abbrev Side (S : Finset G) : Type _ :=
  ((S : Set G) ∪ (S : Set G)⁻¹ : Set G)

/-- The opposite side `σ⁻¹`. -/
private def Side.inv (σ : Side S) : Side S :=
  ⟨(σ : G)⁻¹, inv_mem_of_mem_sides σ.2⟩

private theorem side_inv_inv (σ : Side S) : Side.inv (Side.inv σ) = σ :=
  Subtype.ext (inv_inv (σ : G))

/-- Under the hypothesis on `S`, only the side `1` is its own opposite. -/
private theorem Side.inv_ne (hS₂ : ∀ s ∈ S, s⁻¹ = s → s = 1) {σ : Side S} (h₁ : (σ : G) ≠ 1) :
    Side.inv σ ≠ σ := by
  intro h
  have hσ : (σ : G)⁻¹ = σ := congrArg Subtype.val h
  rcases σ.2 with hs | hs
  · exact h₁ (hS₂ _ hs hσ)
  · exact h₁ (inv_eq_one.1 (hS₂ _ (Set.mem_inv.1 hs) (by rw [inv_inv, hσ])))

/-- The color of the side `σ` of the tile for `a` with neighborhood `N`. -/
private def sideColor (a : A) (N : Side S → Option A) (σ : Side S) : Set (A × Side S) :=
  match N σ with
  | some b => {(a, σ), (b, Side.inv σ)}
  | none => {(a, σ)}

omit [Finite A] in
private theorem mem_sideColor {a : A} {N : Side S → Option A} {σ : Side S} {x : A × Side S} :
    x ∈ sideColor a N σ ↔ x = (a, σ) ∨ ∃ b, N σ = some b ∧ x = (b, Side.inv σ) := by
  unfold sideColor
  cases N σ with
  | none => simp
  | some b => simp

/-- `N` is a neighborhood of `a`: it names only edges of `Γ` from `a`, across sides other
than `1`. -/
private def IsNbhd (Γ : TilesetGraph S A) (a : A) (N : Side S → Option A) : Prop :=
  ∀ σ b, N σ = some b → (a, b, (σ : G)) ∈ Γ.edges ∧ (σ : G) ≠ 1

/-- The Wang tile for `a` with neighborhood `N`, its colors coded by `code`. -/
private def tile (code : Set (A × Side S) → ℕ) (a : A) (N : Side S → Option A) :
    GroupWangTile S ℕ :=
  fun σ ↦ code (sideColor a N σ)

/-- A tile determines the tile of `Γ` it stands for. -/
private theorem eq_of_tile_eq {Γ : TilesetGraph S A} (hS₂ : ∀ s ∈ S, s⁻¹ = s → s = 1)
    {code : Set (A × Side S) → ℕ} (hcode : Function.Injective code) (σ₀ : Side S) {a a' : A}
    {N N' : Side S → Option A} (hN' : IsNbhd Γ a' N') (h : tile code a N = tile code a' N') :
    a = a' := by
  have hc : sideColor a N σ₀ = sideColor a' N' σ₀ := hcode (congrFun h σ₀)
  have hm : (a, σ₀) ∈ sideColor a' N' σ₀ := hc ▸ mem_sideColor.2 (Or.inl rfl)
  rcases mem_sideColor.1 hm with h₁ | ⟨b, hb, h₂⟩
  · exact (Prod.ext_iff.1 h₁).1
  · exact absurd (Prod.ext_iff.1 h₂).2.symm (Side.inv_ne hS₂ (hN' σ₀ b hb).2)

omit [Finite A] in
/-- Tiles that match across `d` name each other across `d`. -/
private theorem eq_some_of_sideColor_eq (hS₂ : ∀ s ∈ S, s⁻¹ = s → s = 1) {a a' : A}
    {N N' : Side S → Option A} {d : Side S} (hd : (d : G) ≠ 1)
    (h : sideColor a N d = sideColor a' N' (Side.inv d)) : N d = some a' := by
  have hm : (a', Side.inv d) ∈ sideColor a N d := h ▸ mem_sideColor.2 (Or.inl rfl)
  rcases mem_sideColor.1 hm with h₁ | ⟨b, hb, h₂⟩
  · exact absurd (Prod.ext_iff.1 h₁).2 (Side.inv_ne hS₂ hd)
  · exact hb.trans (congrArg some (Prod.ext_iff.1 h₂).1.symm)

omit [Finite A] in
/-- Tiles that name each other across `d` match across `d`. -/
private theorem sideColor_eq_of_eq_some {a a' : A} {N N' : Side S → Option A} {d : Side S}
    (h : N d = some a') (h' : N' (Side.inv d) = some a) :
    sideColor a N d = sideColor a' N' (Side.inv d) := by
  simp only [sideColor, h, h', side_inv_inv]
  exact Set.pair_comm _ _

/-- **Tileset graphs give Wang tiles.** Let $G$ be a group and $S$ a finite subset of $G$ that is
nonempty and has no element of order $2$: for $s \in S$, $s^{-1} = s$ implies $s = 1$. For every
tileset graph $\Gamma = (A, B)$ for $(G, S)$ there are a finite set $\tau$ of Wang tiles for
$(G, S)$ with colors in $\mathbb N$ and a map $\pi : \tau \to A$ such that the $\Gamma$-snakes are
exactly the images under $\pi$ of the $\tau$-snakes: for every snake domain $I$ and all maps
$\omega : I \to G$ and $\zeta : I \to A$, the pair $(\omega, \zeta)$ is a $\Gamma$-snake if and
only if $(\omega, \zeta')$ is a $\tau$-snake for some $\zeta' : I \to \tau$ with
$\pi \circ \zeta' = \zeta$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B, Lemma 5. The source states it for every finitely generated group $(G, S)$,
without the map $\pi$, which its proof constructs; the hypotheses that $S$ is nonempty and has
no element of order $2$, and the map $\pi$, are added here. The source also says that $\tau$ is
effectively constructed from $\Gamma$; this is not stated here. -/
theorem TilesetGraph.exists_wangTiles_isSnake_iff (hS : S.Nonempty)
    (hS₂ : ∀ s ∈ S, s⁻¹ = s → s = 1) (Γ : TilesetGraph S A) :
    ∃ (τ : Finset (GroupWangTile S ℕ)) (π : τ → A), ∀ (I : SnakeDomain) (ω : I.carrier → G)
      (ζ : I.carrier → A),
        Γ.IsSnake I ω ζ ↔ ∃ ζ' : I.carrier → τ, IsWangSnake τ I ω ζ' ∧ π ∘ ζ' = ζ := by
  classical
  have : Finite (Side S) := (S.finite_toSet.union S.finite_toSet.inv).to_subtype
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat (Set (A × Side S))
  obtain ⟨s₀, hs₀⟩ := hS
  have hT : {θ | ∃ a N, IsNbhd Γ a N ∧ tile code a N = θ}.Finite :=
    (Set.finite_range fun p : A × (Side S → Option A) ↦ tile code p.1 p.2).subset
      (by rintro _ ⟨a, N, -, rfl⟩; exact ⟨(a, N), rfl⟩)
  have hmem (θ : hT.toFinset) : ∃ a N, IsNbhd Γ a N ∧ tile code a N = θ :=
    hT.mem_toFinset.1 θ.2
  have hlabel (θ : hT.toFinset) (a : A) (N : Side S → Option A) (hN : IsNbhd Γ a N)
      (h : tile code a N = θ) : (hmem θ).choose = a := by
    obtain ⟨N', -, h'⟩ := (hmem θ).choose_spec
    exact eq_of_tile_eq hS₂ hcode ⟨s₀, Or.inl hs₀⟩ hN (h'.trans h.symm)
  refine ⟨hT.toFinset, fun θ ↦ (hmem θ).choose, fun I ω ζ ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · -- The tile at `i` names the tiles of the snake at its two neighbors.
    let nb (i : I.carrier) (σ : Side S) : Option A :=
      if h : ∃ j : I.carrier, ((j : ℤ) = i + 1 ∨ (i : ℤ) = j + 1) ∧ ω j = ω i * σ then
        some (ζ h.choose) else none
    have nb_eq (i j : I.carrier) (σ : Side S) (hj : (j : ℤ) = i + 1 ∨ (i : ℤ) = j + 1)
        (hω : ω j = ω i * σ) : nb i σ = some (ζ j) := by
      have h : ∃ j : I.carrier, ((j : ℤ) = i + 1 ∨ (i : ℤ) = j + 1) ∧ ω j = ω i * σ :=
        ⟨j, hj, hω⟩
      simp only [nb, dite_eq_left h]
      exact congrArg (some ∘ ζ) (hs.injective (h.choose_spec.2.trans hω.symm))
    have hnb (i : I.carrier) : IsNbhd Γ (ζ i) (nb i) := by
      intro σ b hb
      simp only [nb] at hb
      split_ifs at hb with h
      obtain rfl := Option.some.inj hb
      obtain ⟨hj, hω⟩ := h.choose_spec
      have hσ : (σ : G) = (ω i)⁻¹ * ω h.choose := by rw [hω, inv_mul_cancel_left]
      refine ⟨?_, fun h₁ ↦ ?_⟩
      · rcases hj with hj | hj
        · exact (congrArg (fun x ↦ (ζ i, ζ h.choose, x) ∈ Γ.edges) hσ).mpr
            (hs.edge_mem i _ hj)
        · have he := Γ.symm _ _ _ (hs.edge_mem _ i hj)
          rwa [mul_inv_rev, inv_inv, ← hσ] at he
      · have hji := congrArg Subtype.val (hs.injective (inv_mul_eq_one.1 (hσ.symm.trans h₁)))
        omega
    refine ⟨fun i ↦ ⟨tile code (ζ i) (nb i), hT.mem_toFinset.2 ⟨ζ i, nb i, hnb i, rfl⟩⟩,
      ⟨hs.injective, hs.adj, fun i j hij ↦ ?_⟩, funext fun i ↦ hlabel _ _ _ (hnb i) rfl⟩
    have hd := inv_mul_mem_of_adj (hs.adj i j hij)
    refine ⟨hd, congrArg code (sideColor_eq_of_eq_some (nb_eq i j _ (Or.inl hij) ?_)
      (nb_eq j i _ (Or.inr hij) ?_))⟩
    · exact (mul_inv_cancel_left (ω i) (ω j)).symm
    · change ω i = ω j * ((ω i)⁻¹ * ω j)⁻¹
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · rintro ⟨ζ', hw, hπ⟩
    refine ⟨hw.injective, hw.adj, fun i j hij ↦ ?_⟩
    obtain ⟨Ni, hNi, hi⟩ := (hmem (ζ' i)).choose_spec
    obtain ⟨Nj, -, hj⟩ := (hmem (ζ' j)).choose_spec
    obtain ⟨hd, hc⟩ := hw.tiles_match i j hij
    rw [← hi, ← hj] at hc
    have hd₁ : (ω i)⁻¹ * ω j ≠ 1 := fun h₁ ↦ by
      have hij' := congrArg Subtype.val (hw.injective (inv_mul_eq_one.1 h₁))
      omega
    have he := (hNi _ _ (eq_some_of_sideColor_eq (d := ⟨_, hd⟩) hS₂ hd₁ (hcode hc))).1
    rwa [show (hmem (ζ' i)).choose = ζ i from congrFun hπ i,
      show (hmem (ζ' j)).choose = ζ j from congrFun hπ j] at he

end OfTilesetGraph

/-! ### Wang tiles of `ℤ²` -/

/-- **Standard generators of $\mathbb Z^2$.** The set $\{(1, 0), (0, 1)\}$ of the standard
generators of the group $\mathbb Z^2$, with its group law written multiplicatively.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Section 3, Theorem 1 (the standard generating set of $\mathbb Z^2$). -/
def standardGenerators : Finset (Multiplicative (ℤ × ℤ)) :=
  {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)}

/- The sides of a Wang tile for the standard generators of `ℤ²` are the four unit steps. -/
theorem ofAdd_mem_sides_standardGenerators_iff (v : ℤ × ℤ) :
    Multiplicative.ofAdd v ∈
        (standardGenerators : Set (Multiplicative (ℤ × ℤ))) ∪ (standardGenerators : Set _)⁻¹ ↔
      v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, 0) ∨ v = (0, -1) := by
  simp only [standardGenerators, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
    Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff, ← ofAdd_neg,
    EmbeddingLike.apply_eq_iff_eq, neg_eq_iff_eq_neg, Prod.neg_mk, neg_zero]
  tauto

/- The side `(1, 0)`, east. -/
theorem east_mem_sides_standardGenerators :
    Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ∈
      (standardGenerators : Set (Multiplicative (ℤ × ℤ))) ∪ (standardGenerators : Set _)⁻¹ :=
  (ofAdd_mem_sides_standardGenerators_iff _).2 (Or.inl rfl)

/- The side `(0, 1)`, north. -/
theorem north_mem_sides_standardGenerators :
    Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ∈
      (standardGenerators : Set (Multiplicative (ℤ × ℤ))) ∪ (standardGenerators : Set _)⁻¹ :=
  (ofAdd_mem_sides_standardGenerators_iff _).2 (Or.inr (Or.inl rfl))

/- The side `(-1, 0)`, west. -/
theorem west_mem_sides_standardGenerators :
    Multiplicative.ofAdd ((-1, 0) : ℤ × ℤ) ∈
      (standardGenerators : Set (Multiplicative (ℤ × ℤ))) ∪ (standardGenerators : Set _)⁻¹ :=
  (ofAdd_mem_sides_standardGenerators_iff _).2 (Or.inr (Or.inr (Or.inl rfl)))

/- The side `(0, -1)`, south. -/
theorem south_mem_sides_standardGenerators :
    Multiplicative.ofAdd ((0, -1) : ℤ × ℤ) ∈
      (standardGenerators : Set (Multiplicative (ℤ × ℤ))) ∪ (standardGenerators : Set _)⁻¹ :=
  (ofAdd_mem_sides_standardGenerators_iff _).2 (Or.inr (Or.inr (Or.inr rfl)))

/-- **Classical Wang tile of a Wang tile of $\mathbb Z^2$.** For the standard generators
$(1, 0), (0, 1)$ of $\mathbb Z^2$, the classical Wang tile of a Wang tile $\theta$ is the oriented
unit square whose north, east, south and west edges have the colors $\theta(0, 1)$,
$\theta(1, 0)$, $\theta(0, -1)$ and $\theta(-1, 0)$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B, Definition 9, and Section 3, Fig. 1 (classical Wang tiles). -/
def GroupWangTile.toClassical {C : Type*} (θ : GroupWangTile standardGenerators C) :
    Cslib.Decidability.WangTile C where
  north := θ ⟨_, north_mem_sides_standardGenerators⟩
  east := θ ⟨_, east_mem_sides_standardGenerators⟩
  south := θ ⟨_, south_mem_sides_standardGenerators⟩
  west := θ ⟨_, west_mem_sides_standardGenerators⟩

/-- **Wang tiles of $\mathbb Z^2$ are the classical Wang tiles.** For the standard generators
$(1, 0), (0, 1)$ of $\mathbb Z^2$ and every set $C$ of colors, the map sending a Wang tile
$\theta$ for $(\mathbb Z^2, \{(1, 0), (0, 1)\})$ with colors in $C$ to its classical Wang tile,
whose north, east, south and west edges have the colors $\theta(0, 1)$, $\theta(1, 0)$,
$\theta(0, -1)$ and $\theta(-1, 0)$, is a bijection onto the classical Wang tiles with colors in
$C$.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B, Definition 9, and Section 3, Fig. 1 (classical Wang tiles); the source does
not state the bijection, which is proved here. -/
theorem GroupWangTile.toClassical_bijective (C : Type*) :
    Function.Bijective (GroupWangTile.toClassical (C := C)) := by
  classical
  refine ⟨fun θ θ' h ↦ funext fun ⟨x, hx⟩ ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨v, rfl⟩ : ∃ v, Multiplicative.ofAdd v = x := ⟨Multiplicative.toAdd x, rfl⟩
    rcases (ofAdd_mem_sides_standardGenerators_iff v).1 hx with rfl | rfl | rfl | rfl
    · exact congrArg Cslib.Decidability.WangTile.east h
    · exact congrArg Cslib.Decidability.WangTile.north h
    · exact congrArg Cslib.Decidability.WangTile.west h
    · exact congrArg Cslib.Decidability.WangTile.south h
  · refine ⟨fun σ ↦ if (σ : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (0, 1) then t.north
      else if (σ : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (1, 0) then t.east
      else if (σ : Multiplicative (ℤ × ℤ)) = Multiplicative.ofAdd (0, -1) then t.south
      else t.west, ?_⟩
    cases t
    simp [GroupWangTile.toClassical]

/-- **Matching Wang tiles of $\mathbb Z^2$ are matching classical Wang tiles.** For the standard
generators $(1, 0), (0, 1)$ of $\mathbb Z^2$, Wang tiles $\theta, \theta'$ match across $(1, 0)$
exactly when the east edge of the classical Wang tile of $\theta$ has the color of the west edge
of that of $\theta'$, and across $(0, 1)$ exactly when the north edge of the classical Wang tile
of $\theta$ has the color of the south edge of that of $\theta'$: placed at $g$ and at
$g + (1, 0)$, or at $g$ and at $g + (0, 1)$, they meet as classical Wang tiles do.

Source: Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals
of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023,
pp. 46–59, doi:10.1007/978-3-031-43587-4_4; read in arXiv:2307.12655v1, whose numbering is
used: Appendix B (the $\tau$-snakes, defined after Definition 9), and Section 3, Fig. 1
(classical Wang tiles); the source does not state this, which is proved here. -/
theorem GroupWangTile.matches_iff_toClassical {C : Type*}
    (θ θ' : GroupWangTile standardGenerators C) :
    (θ.Matches θ' (Multiplicative.ofAdd (1, 0)) ↔ θ.toClassical.east = θ'.toClassical.west) ∧
      (θ.Matches θ' (Multiplicative.ofAdd (0, 1)) ↔
        θ.toClassical.north = θ'.toClassical.south) := by
  have hw : (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))⁻¹ = Multiplicative.ofAdd (-1, 0) := by
    rw [← ofAdd_neg, Prod.neg_mk, neg_zero]
  have hs : (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))⁻¹ = Multiplicative.ofAdd (0, -1) := by
    rw [← ofAdd_neg, Prod.neg_mk, neg_zero]
  refine ⟨⟨fun ⟨_, h⟩ ↦ h.trans (congrArg θ' (Subtype.ext hw)),
    fun h ↦ ⟨east_mem_sides_standardGenerators, h.trans (congrArg θ' (Subtype.ext hw.symm))⟩⟩,
    ⟨fun ⟨_, h⟩ ↦ h.trans (congrArg θ' (Subtype.ext hs)),
    fun h ↦ ⟨north_mem_sides_standardGenerators, h.trans (congrArg θ' (Subtype.ext hs.symm))⟩⟩⟩

end Cslib.Decidability.DominoSnake
