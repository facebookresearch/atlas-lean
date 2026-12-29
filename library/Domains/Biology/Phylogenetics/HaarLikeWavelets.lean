/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.LastOneOutGenes
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Haar-like wavelets and the phylogenetic covariance matrix of a planted tree

A planted tree has a root `◦` joined by a single edge to the rest of the tree, every other vertex
being a leaf or having an ordered, possibly empty, list of children; with real edge lengths `ℓ`,
its phylogenetic covariance matrix `C` has rows and columns indexed by the leaves, with `C(i, j)`
the length of the part shared by the paths from `◦` to `i` and to `j`. Svihla and Lladser show
that the Haar-like wavelets of a `k`-regular planted tree form an orthonormal basis of the
functions on its leaves (Section 2, p. 4) and that `C` maps a wavelet `ψ` at the internal vertex
`v` to the function `i ↦ ℓ*(i, v) ψ(i)`, where the multiplier `ℓ*(i, v)`, the trace length of the
path between the leaf `i` and `v`, depends on both `i` and `v` (Theorem 2.1, p. 5). They also
bound the fraction of nonzero entries of `Φᵀ C Φ`, where `Φ` is the matrix whose columns are the
wavelets, in terms of the internal path length (Theorem 3.1, pp. 6–7). So most entries of
`Φᵀ C Φ` vanish when the internal path length is small compared with the square of the number of
internal vertices (Corollary 3.1, p. 7), as it is, with probability tending to one, for uniformly
random `k`-regular trees (Corollary 3.3 and its proof, p. 14). For some `k`-regular trees, such as
the caterpillar trees of Example 3.2 (p. 8), the bound is trivial.

## Main definitions

* `IsRegular k T`: every vertex of `T` other than the root that is not a leaf has `k` children.
* `phylogeneticCovariance T ℓ`: the covariance matrix `C`.
* `edgeTraceLength T ℓ e = |L(e)| ℓ(e)` and `pathTraceLength T ℓ u v`, the sum of the trace
  lengths of the edges of the path between the vertices `u` and `v` (Svihla and Lladser's `ℓ*`).
* `haarWavelet T`: the Haar-like wavelets, indexed by `HaarIndex T`: `none` for the root and
  `some ⟨v, n⟩` for a vertex `v` other than the root that is not a leaf and `1 ≤ n < arity T v`.
* `haarMatrix T`: the matrix `Φ` whose columns are the wavelets.
* `vanishingFraction T ℓ`: the fraction `ζ` of vanishing entries of `Φᵀ C Φ`.
* `internalPathLength T`: the sum of the depths of the internal vertices, the root included.

## Main results

* `card_leaf_of_isRegular`: for `k ≥ 1`, a `k`-regular planted tree with `|I|` internal vertices
  (the root included) has `1 + (k - 1)(|I| - 1)` leaves.
* `exists_orthonormalBasis_haarWavelet`: for `k ≥ 1`, the Haar-like wavelets of a `k`-regular
  planted tree form an orthonormal basis of the functions on its leaves.
* `phylogeneticCovariance_mulVec_haarWavelet`: on every planted tree, `C ψ = diag(ℓ*(L, v)) ψ` for
  every wavelet `ψ` at the internal vertex `v`, that is `(C ψ)(i) = ℓ*(i, v) ψ(i)` for every leaf
  `i`, where the multiplier `ℓ*(i, v)` (`pathTraceLength T ℓ (some (leafEdge T i)) a.vertex` for
  the wavelet index `a`) depends on both `i` and `v`: the diagonal matrix is taken at the vertex of
  the wavelet.
* `one_sub_vanishingFraction_le`: for `k ≥ 2` and a `k`-regular planted tree,
  `1 - ζ ≤ (k - 1)² / |I| + 2 (k - 1)² IPL(T) / |I|²`.
* `tendsto_vanishingFraction_one`: `ζ → 1` along `k`-regular planted trees whose number `|I|` of
  internal vertices tends to infinity with `IPL(T) / |I|² → 0`.

The mean and the variance of the internal path length of a uniformly random `k`-regular tree, and
the convergence of `ζ` to `1` in probability, for positive edge lengths, that Svihla and Lladser
deduce from them, are stated as wanted results.

## Implementation notes

Planted trees are `LastOneOutGenes.PlantedTree`: `node a m sub` is a stem edge whose lower end has
the `m` children `sub 0, …, sub (m - 1)`, and the top of the outermost stem is the root `◦`. The
leaves are the lower ends of the `leaf` edges, so the lower end of `node a 0 sub` is a vertex that
is not a leaf and has no children. The vertices are `◦` (`none : Option T.Edge`) and the lower
ends of the edges (`some e`); the internal vertices other than `◦` form `InternalVertex T`. Each
edge is located by the list `edgeAddr T e` of the child indices met on the way down from the
outermost stem, so that an edge lies above a vertex exactly when its list is a prefix of the
vertex's. The recursions over planted trees (`edgeAddr`, `InternalVertex` and its instances,
`instDecidableEqLeaf`, `card_option_internalVertex_node`) are adapted from those of
`LastOneOutGenes` (`label`, `Edge`, `instFintypeEdge`, `instDecidableEqEdge`, `card_edge_node`).

The covariance matrix, the trace lengths and the wavelets are defined for every planted tree and
all real edge lengths; Svihla and Lladser work with `k`-regular trees, `k ≥ 2`, and edge lengths in
`ℝ₊`. At a vertex one of whose children has no leaf below it (the lower end of a stem with no
children, which no `k`-regular tree with `k ≥ 1` has), the formula of a wavelet reads `x / 0` as
`0`. The leafwise multiplier form `(C ψ)(i) = ℓ*(i, v) ψ(i)` holds on every planted tree, with no
regularity or sign condition. The wavelets of a `k`-regular tree form an orthonormal basis for
every `k ≥ 1`; for other planted trees the columns of the Haar-like matrix need not form a basis:
a root edge above a vertex whose children are a leaf and a vertex with no children gives one leaf
and two wavelets, one of them zero. The source credits the mutual orthogonality of the wavelets
to Gavish, Nadler and Coifman; it is derived here from the nesting of the leaf sets.

## References

* S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of k-Regular
  Trees*, arXiv:2405.17847v1 (2024), <https://arxiv.org/abs/2405.17847v1>.
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace Domains.Biology.Phylogenetics.HaarLikeWavelets

open LastOneOutGenes LastOneOutGenes.PlantedTree

variable {α : Type*}

/-! ### Addresses, internal vertices and leaf sets -/

-- The child indices met along the path from the stem of `T` down to the edge `e`.
@[nolint docBlame]
def edgeAddr : (T : PlantedTree α) → T.Edge → List ℕ
  | .leaf _, _ => []
  | .node _ _ _, none => []
  | .node _ _ sub, some ⟨i, e⟩ => (i : ℕ) :: edgeAddr (sub i) e

instance instDecidableEqLeaf : (T : PlantedTree α) → DecidableEq T.Leaf
  | .leaf _ => inferInstanceAs (DecidableEq Unit)
  | .node _ k sub =>
    letI := fun i => instDecidableEqLeaf (sub i)
    inferInstanceAs (DecidableEq (Σ i : Fin k, (sub i).Leaf))

-- The edge whose lower end is the leaf `x`.
@[nolint docBlame]
def leafEdge : (T : PlantedTree α) → T.Leaf → T.Edge
  | .leaf _, _ => ()
  | .node _ _ sub, ⟨i, x⟩ => some ⟨i, leafEdge (sub i) x⟩

-- The internal vertices of `T` other than the root: the lower ends of the stems of the subtrees
-- of `T` that are nodes.
@[nolint docBlame]
def InternalVertex : PlantedTree α → Type
  | .leaf _ => Empty
  | .node _ k sub => Option (Σ i : Fin k, InternalVertex (sub i))

instance instFintypeInternalVertex : (T : PlantedTree α) → Fintype (InternalVertex T)
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .node _ k sub =>
    letI := fun i => instFintypeInternalVertex (sub i)
    inferInstanceAs (Fintype (Option (Σ i : Fin k, InternalVertex (sub i))))

instance instDecidableEqInternalVertex : (T : PlantedTree α) → DecidableEq (InternalVertex T)
  | .leaf _ => inferInstanceAs (DecidableEq Empty)
  | .node _ k sub =>
    letI := fun i => instDecidableEqInternalVertex (sub i)
    inferInstanceAs (DecidableEq (Option (Σ i : Fin k, InternalVertex (sub i))))

-- The edge whose lower end is the internal vertex `v`.
@[nolint docBlame]
def vertexEdge : (T : PlantedTree α) → InternalVertex T → T.Edge
  | .leaf _, v => (v : Empty).elim
  | .node _ _ _, none => none
  | .node _ _ sub, some ⟨i, v⟩ => some ⟨i, vertexEdge (sub i) v⟩

-- The number of children of the internal vertex `v`.
@[nolint docBlame]
def arity : (T : PlantedTree α) → InternalVertex T → ℕ
  | .leaf _, v => (v : Empty).elim
  | .node _ k _, none => k
  | .node _ _ sub, some ⟨i, v⟩ => arity (sub i) v

/-- **k-regular planted tree.** A planted tree has a root $\circ$ joined by a single edge to the
rest of the tree, every other vertex being a leaf or having an ordered, possibly empty, list of
children. It is $k$-regular when every vertex other than $\circ$ that is not a leaf has exactly
$k$ children.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Section 1.1, p. 3, which defines $k$-regular trees for
$k \ge 2$. -/
def IsRegular (k : ℕ) : PlantedTree α → Prop
  | .leaf _ => True
  | .node _ m sub => m = k ∧ ∀ i, IsRegular k (sub i)

-- The leaves below the edge `e`.
@[nolint docBlame]
def leavesBelow (T : PlantedTree α) (e : T.Edge) : Finset T.Leaf :=
  univ.filter fun x => edgeAddr T e <+: edgeAddr T (leafEdge T x)

-- The leaves below the `j`-th child (counted from `0`) of the internal vertex `v`.
@[nolint docBlame]
def childLeaves (T : PlantedTree α) (v : InternalVertex T) (j : ℕ) : Finset T.Leaf :=
  univ.filter fun x => edgeAddr T (vertexEdge T v) ++ [j] <+: edgeAddr T (leafEdge T x)

-- The edge `e` lies on the path from the root to the vertex `u`; the vertices are `none`, the
-- root, and `some e'`, the lower end of the edge `e'`.
@[nolint docBlame]
def IsAbove (T : PlantedTree α) (e : T.Edge) : Option T.Edge → Prop
  | none => False
  | some e' => edgeAddr T e <+: edgeAddr T e'

instance instDecidablePredIsAbove (T : PlantedTree α) (e : T.Edge) :
    DecidablePred (IsAbove T e)
  | none => inferInstanceAs (Decidable False)
  | some e' => inferInstanceAs (Decidable (edgeAddr T e <+: edgeAddr T e'))

/-- **Phylogenetic covariance matrix of a planted tree.** Let $T$ be a planted tree (a root
$\circ$ joined by a single edge to the rest of the tree, every other vertex being a leaf or having
an ordered, possibly empty, list of children) with leaf set $L$ and real edge lengths $\ell(e)$.
Its phylogenetic covariance matrix is the $L \times L$ matrix

$$C(i, j) = \sum_{e \in [i \wedge j, \circ]} \ell(e),$$

the sum of $\ell(e)$ over the edges $e$ lying on both the path from $\circ$ to $i$ and the path
from $\circ$ to $j$, which form the path $[i \wedge j, \circ]$ between $\circ$ and the last common
ancestor $i \wedge j$ of $i$ and $j$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), abstract, p. 1; equation (2), p. 2, which takes the
edge lengths in $\mathbb R_+$. -/
noncomputable def phylogeneticCovariance (T : PlantedTree α) (ℓ : T.Edge → ℝ) :
    Matrix T.Leaf T.Leaf ℝ :=
  fun i j => ∑ e with i ∈ leavesBelow T e ∧ j ∈ leavesBelow T e, ℓ e

/-- **Trace length of an edge of a planted tree.** For a planted tree $T$ (a root $\circ$ joined
by a single edge to the rest of the tree, every other vertex being a leaf or having an ordered,
possibly empty, list of children) with real edge lengths $\ell(e)$, the trace length of an edge
$e$ is $\ell^*(e) = |L(e)|\,\ell(e)$, where $L(e)$ is the set of the leaves below $e$, those whose
path to $\circ$ contains $e$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Section 1.1, p. 3, which takes the edge lengths in
$\mathbb R_+$. -/
noncomputable def edgeTraceLength (T : PlantedTree α) (ℓ : T.Edge → ℝ) (e : T.Edge) : ℝ :=
  (leavesBelow T e).card * ℓ e

/-- **Trace length of a path in a planted tree.** Let $T$ be a planted tree (a root $\circ$ joined
by a single edge to the rest of the tree, every other vertex being a leaf or having an ordered,
possibly empty, list of children) with real edge lengths $\ell(e)$; its vertices are $\circ$ and
the lower ends of the edges. Write $L(e)$ for the set of the leaves below an edge $e$, those whose
path to $\circ$ contains $e$. For vertices $u$ and $v$,

$$\ell^*(u, v) = \sum_{e \in [u, v]} |L(e)|\,\ell(e),$$

the sum of the trace lengths $|L(e)|\,\ell(e)$ of the edges $e$ of the path $[u, v]$ between $u$
and $v$, which are the edges lying on exactly one of the paths from $\circ$ to $u$ and from $\circ$
to $v$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Section 1.1, p. 3, which takes the edge lengths in
$\mathbb R_+$. -/
noncomputable def pathTraceLength (T : PlantedTree α) (ℓ : T.Edge → ℝ) (u v : Option T.Edge) :
    ℝ :=
  ∑ e with ¬(IsAbove T e u ↔ IsAbove T e v), edgeTraceLength T ℓ e

-- The index set of the Haar-like wavelets: `none` for the root and `some ⟨v, n⟩` for the
-- internal vertex `v` and `1 ≤ n < arity T v`.
@[nolint docBlame]
abbrev HaarIndex (T : PlantedTree α) : Type :=
  Option (Σ v : InternalVertex T, Finset.Ico 1 (arity T v))

-- The internal vertex of a wavelet index (`none` is the root).
@[nolint docBlame]
def HaarIndex.vertex {T : PlantedTree α} : HaarIndex T → Option T.Edge
  | none => none
  | some ⟨v, _⟩ => some (vertexEdge T v)

/-- **Haar-like wavelets of a planted tree.** Let $T$ be a planted tree (a root $\circ$ joined by
a single edge to the rest of the tree, every other vertex being a leaf or having an ordered,
possibly empty, list of children) with leaf set $L$, and write $L(w)$ for the set of the leaves
below a vertex $w$. The Haar-like wavelets of $T$ are the functions $L \to \mathbb R$

$$\phi_\circ \equiv |L|^{-1/2}, \qquad
\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} -
\sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})},$$

one $\phi_{v,n}$ for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_m$, and each integer $1 \le n < m$, where $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$
and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$. A fraction with denominator $0$, as happens when no
leaf lies below $v_1, \dots, v_n$ or below $v_{n+1}$, is read as $0$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Definition 2.1, p. 4, which defines them for
$k$-regular trees with $k \ge 2$. -/
noncomputable def haarWavelet (T : PlantedTree α) : HaarIndex T → T.Leaf → ℝ
  | none => fun _ => 1 / √(Fintype.card T.Leaf)
  | some ⟨v, n⟩ => fun x =>
    let A := (range n).biUnion (childLeaves T v)
    let B := childLeaves T v n
    (if x ∈ A then √(B.card / (A.card * (A ∪ B).card)) else 0) -
      (if x ∈ B then √(A.card / (B.card * (A ∪ B).card)) else 0)

/-- **Haar-like matrix of a planted tree.** For a planted tree $T$ (a root $\circ$ joined by a
single edge to the rest of the tree, every other vertex being a leaf or having an ordered, possibly
empty, list of children) with leaf set $L$, the matrix $\Phi$ with rows indexed by $L$ and one
column for each Haar-like wavelet $\phi$ of $T$, that column being $\phi$:
$\Phi(i, \phi) = \phi(i)$. Writing $L(w)$ for the set of the leaves below a vertex $w$, the
Haar-like wavelets are the functions $L \to \mathbb R$

$$\phi_\circ \equiv |L|^{-1/2}, \qquad
\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} -
\sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})},$$

one $\phi_{v,n}$ for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_m$, and each integer $1 \le n < m$, where $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$
and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$, a fraction with denominator $0$ being read as $0$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Definition 3.1, p. 6, which defines it for $k$-regular
trees with $k \ge 2$. -/
noncomputable def haarMatrix (T : PlantedTree α) : Matrix T.Leaf (HaarIndex T) ℝ :=
  fun x a => haarWavelet T a x

/-- **Vanishing fraction of a phylogenetic covariance matrix transformed by the Haar-like matrix.**
Let $T$ be a planted tree (a root $\circ$ joined by a single edge to the rest of the tree, every
other vertex being a leaf or having an ordered, possibly empty, list of children) with leaf set
$L$ and real edge lengths $\ell(e)$. Let $C$ be its phylogenetic covariance matrix ($C(i, j)$ is
the sum of $\ell(e)$ over the edges $e$ on both paths from $\circ$ to the leaves $i$ and $j$) and
$\Phi$ its Haar-like matrix, whose columns are the Haar-like wavelets of $T$: writing $L(w)$ for
the set of the leaves below a vertex $w$, these are the functions $L \to \mathbb R$

$$\phi_\circ \equiv |L|^{-1/2}, \qquad
\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} -
\sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})},$$

one $\phi_{v,n}$ for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_m$, and each integer $1 \le n < m$, where $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$
and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$, a fraction with denominator $0$ being read as $0$. The
fraction $\zeta$ of vanishing entries of $\Phi^\top C \Phi$ is the number of pairs
$(\phi, \phi')$ of wavelets with $(\Phi^\top C \Phi)(\phi, \phi') = 0$, divided by the square of
the number of wavelets.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Theorem 3.1, p. 6, which considers $k$-regular trees
with $k \ge 2$ and edge lengths in $\mathbb R_+$. -/
noncomputable def vanishingFraction (T : PlantedTree α) (ℓ : T.Edge → ℝ) : ℝ :=
  (#{p : HaarIndex T × HaarIndex T |
      ((haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T) p.1 p.2 = 0} : ℝ) /
    (Fintype.card (HaarIndex T) : ℝ) ^ 2

/-- **Internal path length of a planted tree.** For a planted tree $T$ (a root $\circ$ joined by
a single edge to the rest of the tree, every other vertex being a leaf or having an ordered,
possibly empty, list of children), the internal path length is

$$\mathrm{IPL}(T) = \sum_{v \in I} \mathrm{depth}(v),$$

where $I$ is the set of internal vertices, $\circ$ and the other vertices that are not leaves
(those without children included), and $\mathrm{depth}(v)$ is the number of edges on the path
between $v$ and $\circ$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Section 1.1, p. 3. -/
noncomputable def internalPathLength (T : PlantedTree α) : ℕ :=
  ∑ v : Option (InternalVertex T), #{e | IsAbove T e (v.map (vertexEdge T))}

-- The `k`-regular planted tree shapes (trees with labels in `Unit`) with `N` internal vertices,
-- the root included.
@[nolint docBlame]
def regularShapes (k N : ℕ) : Set (PlantedTree Unit) :=
  {T | IsRegular k T ∧ Fintype.card (Option (InternalVertex T)) = N}

/-! ### The covariance matrix applied to a vector -/

lemma mem_leavesBelow {T : PlantedTree α} {e : T.Edge} {x : T.Leaf} :
    x ∈ leavesBelow T e ↔ edgeAddr T e <+: edgeAddr T (leafEdge T x) := by
  simp [leavesBelow]

lemma mem_childLeaves {T : PlantedTree α} {v : InternalVertex T} {j : ℕ} {x : T.Leaf} :
    x ∈ childLeaves T v j ↔ edgeAddr T (vertexEdge T v) ++ [j] <+: edgeAddr T (leafEdge T x) := by
  simp [childLeaves]

lemma phylogeneticCovariance_mulVec_apply (T : PlantedTree α) (ℓ : T.Edge → ℝ) (ψ : T.Leaf → ℝ)
    (y : T.Leaf) :
    (phylogeneticCovariance T ℓ *ᵥ ψ) y =
      ∑ e, if y ∈ leavesBelow T e then ℓ e * ∑ x ∈ leavesBelow T e, ψ x else 0 := by
  simp only [mulVec, dotProduct, phylogeneticCovariance, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases hy : y ∈ leavesBelow T e
  · simp only [hy, true_and, ↓reduceIte, mul_sum, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  · simp [hy]

/-! ### Prefixes of addresses -/

private lemma eq_of_concat_prefix {p q : List ℕ} {i j : ℕ} (hi : p ++ [i] <+: q)
    (hj : p ++ [j] <+: q) : i = j := by
  have h := (List.prefix_of_prefix_length_le hi hj (by simp)).eq_of_length (by simp)
  simpa using h

private lemma not_concat_prefix_of_prefix {a p : List ℕ} {i : ℕ} (h : a <+: p) :
    ¬ p ++ [i] <+: a := fun h' => by
  have h1 := h'.length_le
  have h2 := h.length_le
  simp only [List.length_append, List.length_singleton] at h1
  omega

/-! ### Values of the wavelets -/

private lemma mem_lower_iff {T : PlantedTree α} {v : InternalVertex T} {n i : ℕ} {x : T.Leaf}
    (hx : edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T x)) :
    x ∈ (range n).biUnion (childLeaves T v) ↔ i < n := by
  simp only [mem_biUnion, mem_range, childLeaves, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hjx⟩
    rwa [eq_of_concat_prefix hx hjx]
  · exact fun h => ⟨i, h, hx⟩

private lemma mem_childLeaves_iff {T : PlantedTree α} {v : InternalVertex T} {n i : ℕ} {x : T.Leaf}
    (hx : edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T x)) :
    x ∈ childLeaves T v n ↔ i = n := by
  simp only [childLeaves, mem_filter, mem_univ, true_and]
  exact ⟨fun h => eq_of_concat_prefix hx h, fun h => h ▸ hx⟩

-- A wavelet at an internal vertex `v` is constant on the leaves below each child of `v`.
private lemma haarWavelet_some_eq_of_prefix {T : PlantedTree α} {v : InternalVertex T}
    {n : Finset.Ico 1 (arity T v)} {x y : T.Leaf} {i : ℕ}
    (hx : edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T x))
    (hy : edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T y)) :
    haarWavelet T (some ⟨v, n⟩) x = haarWavelet T (some ⟨v, n⟩) y := by
  simp only [haarWavelet, mem_lower_iff hx, mem_lower_iff hy, mem_childLeaves_iff hx,
    mem_childLeaves_iff hy]

-- A wavelet at an internal vertex `v` vanishes off the leaves below `v`.
private lemma haarWavelet_some_eq_zero {T : PlantedTree α} {v : InternalVertex T}
    {n : Finset.Ico 1 (arity T v)} {x : T.Leaf}
    (hx : ∀ i, ¬ edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T x)) :
    haarWavelet T (some ⟨v, n⟩) x = 0 := by
  have hA : x ∉ (range (n : ℕ)).biUnion (childLeaves T v) := by
    simp only [mem_biUnion, mem_range, childLeaves, mem_filter, mem_univ, true_and, not_exists,
      not_and]
    exact fun j _ => hx j
  have hB : x ∉ childLeaves T v n := by
    simp only [childLeaves, mem_filter, mem_univ, true_and]
    exact hx _
  simp only [haarWavelet, hA, hB, ↓reduceIte, sub_zero]

private lemma mul_sqrt_balance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * √(b / (a * (a + b))) = b * √(a / (b * (a + b))) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  have h1 : 0 ≤ a * √(b / (a * (a + b))) := by positivity
  have h2 : 0 ≤ b * √(a / (b * (a + b))) := by positivity
  refine (pow_left_inj₀ h1 h2 two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

lemma haarWavelet_none_apply (T : PlantedTree α) (x : T.Leaf) :
    haarWavelet T none x = 1 / √(Fintype.card T.Leaf) :=
  rfl

lemma haarWavelet_some_apply (T : PlantedTree α) (v : InternalVertex T)
    (n : Finset.Ico 1 (arity T v))
    (x : T.Leaf) :
    haarWavelet T (some ⟨v, n⟩) x =
      (if x ∈ (range (n : ℕ)).biUnion (childLeaves T v) then
        √((childLeaves T v n).card / (((range (n : ℕ)).biUnion (childLeaves T v)).card *
          ((range (n : ℕ)).biUnion (childLeaves T v) ∪ childLeaves T v n).card)) else 0) -
      (if x ∈ childLeaves T v n then
        √(((range (n : ℕ)).biUnion (childLeaves T v)).card / ((childLeaves T v n).card *
          ((range (n : ℕ)).biUnion (childLeaves T v) ∪ childLeaves T v n).card)) else 0) :=
  rfl

-- A wavelet at an internal vertex other than the root has mean zero.
lemma sum_haarWavelet_some (T : PlantedTree α) (v : InternalVertex T)
    (n : Finset.Ico 1 (arity T v)) :
    ∑ x, haarWavelet T (some ⟨v, n⟩) x = 0 := by
  simp only [haarWavelet_some_apply]
  set A := (range (n : ℕ)).biUnion (childLeaves T v)
  set B := childLeaves T v n
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, mem_biUnion, mem_range, childLeaves, mem_filter, mem_univ, true_and] at hxA
    obtain ⟨j, hj, hjx⟩ := hxA
    rw [mem_childLeaves_iff hjx] at hxB
    omega
  have hcard : ((A ∪ B).card : ℝ) = A.card + B.card := by
    rw [card_union_of_disjoint hdisj]; push_cast; ring
  rw [sum_sub_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const,
    nsmul_eq_mul,
    nsmul_eq_mul, hcard, sub_eq_zero]
  exact mul_sqrt_balance (by positivity) (by positivity)

/-! ### The covariance matrix on a wavelet: a leafwise multiplier -/

theorem phylogeneticCovariance_mulVec_haarWavelet_apply (T : PlantedTree α) (ℓ : T.Edge → ℝ)
    (a : HaarIndex T) (y : T.Leaf) :
    (phylogeneticCovariance T ℓ *ᵥ haarWavelet T a) y =
      pathTraceLength T ℓ (some (leafEdge T y)) a.vertex * haarWavelet T a y := by
  rw [phylogeneticCovariance_mulVec_apply, pathTraceLength, sum_filter, sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rcases a with _ | ⟨v, n⟩
  · simp only [HaarIndex.vertex, IsAbove, mem_leavesBelow, edgeTraceLength, iff_false, not_not,
      haarWavelet, sum_const, nsmul_eq_mul]
    split_ifs <;> ring
  simp only [HaarIndex.vertex, IsAbove, mem_leavesBelow, edgeTraceLength]
  by_cases hy : edgeAddr T e <+: edgeAddr T (leafEdge T y)
  · by_cases hs : ∃ i, edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T e
    · obtain ⟨i, hi⟩ := hs
      have hsum : ∑ x ∈ leavesBelow T e, haarWavelet T (some ⟨v, n⟩) x =
          (leavesBelow T e).card * haarWavelet T (some ⟨v, n⟩) y := by
        rw [sum_congr rfl fun x hx => haarWavelet_some_eq_of_prefix
          (hi.trans (mem_leavesBelow.1 hx)) (hi.trans hy), sum_const, nsmul_eq_mul]
      have hnot : ¬ edgeAddr T e <+: edgeAddr T (vertexEdge T v) :=
        fun h => not_concat_prefix_of_prefix h hi
      simp only [hy, hnot, hsum, ↓reduceIte, iff_false, not_true_eq_false, not_false_eq_true]
      ring
    · push Not at hs
      by_cases hp : edgeAddr T e <+: edgeAddr T (vertexEdge T v)
      · have hsum : ∑ x ∈ leavesBelow T e, haarWavelet T (some ⟨v, n⟩) x = 0 := by
          rw [← sum_haarWavelet_some T v n]
          refine sum_subset (subset_univ _) fun x _ hx => haarWavelet_some_eq_zero fun i hi => ?_
          exact hx (mem_leavesBelow.2 (hp.trans ((List.prefix_append _ _).trans hi)))
        simp [hy, hp, hsum]
      · have hzero : ∀ x ∈ leavesBelow T e, haarWavelet T (some ⟨v, n⟩) x = 0 := by
          intro x hx
          refine haarWavelet_some_eq_zero fun i hi => ?_
          rcases List.prefix_or_prefix_of_prefix (mem_leavesBelow.1 hx) hi with h | h
          · by_cases heq : edgeAddr T e = edgeAddr T (vertexEdge T v) ++ [i]
            · exact hs i (heq ▸ List.prefix_refl _)
            · exact hp ((List.prefix_concat_iff.mp h).resolve_left heq)
          · exact hs i h
        simp [hy, hp, sum_eq_zero hzero, hzero y (mem_leavesBelow.2 hy)]
  · by_cases hp : edgeAddr T e <+: edgeAddr T (vertexEdge T v)
    · have hψ : haarWavelet T (some ⟨v, n⟩) y = 0 := haarWavelet_some_eq_zero fun i hi =>
        hy (hp.trans ((List.prefix_append _ _).trans hi))
      simp [hy, hp, hψ]
    · simp [hy, hp]

/-- **The covariance matrix multiplies each Haar-like wavelet leafwise by trace lengths.** Let $T$
be a planted tree (a root $\circ$ joined by a single edge to the rest of the tree, every other
vertex being a leaf or having an ordered, possibly empty, list of children) with leaf set $L$ and
real edge lengths $\ell(e)$, and let $C$ be its phylogenetic covariance matrix: $C(i, j)$ is the
sum of $\ell(e)$ over the edges $e$ on both paths from $\circ$ to $i$ and to $j$. Let $\psi$ be a
Haar-like wavelet of $T$ associated with the internal vertex $v$: either $v = \circ$ and
$\psi \equiv |L|^{-1/2}$, or $v \ne \circ$ is not a leaf, has children $v_1, \dots, v_m$,
$1 \le n < m$ and

$$\psi = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} -
\sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})},$$

where $L(w)$ is the set of the leaves below a vertex $w$, $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$,
$L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$ and a fraction with denominator $0$ is read as $0$. Then
$C\psi = \mathrm{diag}(\ell^*(L, v))\,\psi$, that is, $(C\psi)(i) = \ell^*(i, v)\,\psi(i)$ for
every leaf $i$, where $\ell^*(i, v)$ is the sum of $|L(e)|\,\ell(e)$ over the edges $e$ of the path
between $i$ and $v$ and $L(e)$ is the set of the leaves below the edge $e$. The multiplier
$\ell^*(i, v)$ depends on both the leaf $i$ and the vertex $v$ of $\psi$: the diagonal matrix
$\mathrm{diag}(\ell^*(L, v))$ is taken at the vertex of the wavelet.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Theorem 2.1, p. 5, which states it for $k$-regular
trees with $k \ge 2$ and edge lengths in $\mathbb R_+$. -/
theorem phylogeneticCovariance_mulVec_haarWavelet (T : PlantedTree α) (ℓ : T.Edge → ℝ)
    (a : HaarIndex T) :
    phylogeneticCovariance T ℓ *ᵥ haarWavelet T a =
      diagonal (fun y => pathTraceLength T ℓ (some (leafEdge T y)) a.vertex) *ᵥ
        haarWavelet T a := by
  ext y
  rw [mulVec_diagonal, phylogeneticCovariance_mulVec_haarWavelet_apply]

/-! ### The structure of a planted tree -/

@[simp] lemma edgeAddr_node_none (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) :
    edgeAddr (.node a k sub) (none : (PlantedTree.node a k sub).Edge) = [] := rfl

@[simp] lemma edgeAddr_node_some {a : α} {k : ℕ} {sub : Fin k → PlantedTree α} (i : Fin k)
    (e : (sub i).Edge) :
    edgeAddr (.node a k sub) (some ⟨i, e⟩ : (PlantedTree.node a k sub).Edge) =
      (i : ℕ) :: edgeAddr (sub i) e := rfl

@[simp] lemma leafEdge_node {a : α} {k : ℕ} {sub : Fin k → PlantedTree α} (i : Fin k)
    (x : (sub i).Leaf) :
    leafEdge (.node a k sub) (⟨i, x⟩ : (PlantedTree.node a k sub).Leaf) =
      some ⟨i, leafEdge (sub i) x⟩ := rfl

@[simp] lemma vertexEdge_node_none (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) :
    vertexEdge (.node a k sub) (none : InternalVertex (.node a k sub)) = none := rfl

@[simp] lemma vertexEdge_node_some {a : α} {k : ℕ} {sub : Fin k → PlantedTree α} (i : Fin k)
    (v : InternalVertex (sub i)) :
    vertexEdge (.node a k sub) (some ⟨i, v⟩ : InternalVertex (.node a k sub)) =
      some ⟨i, vertexEdge (sub i) v⟩ := rfl

lemma edgeAddr_injective : ∀ T : PlantedTree α, Function.Injective (edgeAddr T)
  | .leaf _ => fun _ _ _ => rfl
  | .node _ k sub => by
    rintro (_ | ⟨i, e⟩) (_ | ⟨j, e'⟩) h
    · rfl
    · simp at h
    · simp at h
    · simp only [edgeAddr_node_some, List.cons.injEq] at h
      obtain ⟨hij, h⟩ := h
      obtain rfl : i = j := Fin.ext hij
      rw [edgeAddr_injective (sub i) h]

lemma vertexEdge_injective : ∀ T : PlantedTree α, Function.Injective (vertexEdge T)
  | .leaf _ => fun v => (v : Empty).elim
  | .node _ k sub => by
    rintro (_ | ⟨i, v⟩) (_ | ⟨j, w⟩) h
    · rfl
    · simp at h
    · simp at h
    · obtain ⟨hij, h'⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h)
      subst hij
      rw [vertexEdge_injective (sub i) (eq_of_heq h')]

lemma arity_eq_of_isRegular {k : ℕ} :
    ∀ {T : PlantedTree α}, IsRegular k T → ∀ v : InternalVertex T, arity T v = k
  | .leaf _, _, v => (v : Empty).elim
  | .node _ _ _, h, none => h.1
  | .node _ _ _, h, some ⟨i, v⟩ => arity_eq_of_isRegular (h.2 i) v

lemma nonempty_leaf_of_isRegular {k : ℕ} (hk : 0 < k) :
    ∀ {T : PlantedTree α}, IsRegular k T → Nonempty T.Leaf
  | .leaf _, _ => ⟨()⟩
  | .node _ _ sub, h => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨x⟩ := nonempty_leaf_of_isRegular hk (h ⟨0, hk⟩)
    exact ⟨⟨⟨0, hk⟩, x⟩⟩

lemma childLeaves_nonempty_of_isRegular {k : ℕ} (hk : 0 < k) :
    ∀ {T : PlantedTree α}, IsRegular k T → ∀ (v : InternalVertex T) (j : ℕ), j < arity T v →
      (childLeaves T v j).Nonempty
  | .leaf _, _, v, _, _ => (v : Empty).elim
  | .node _ _ sub, h, none, j, hj => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨x⟩ := nonempty_leaf_of_isRegular hk (h ⟨j, hj⟩)
    exact ⟨⟨⟨j, hj⟩, x⟩, mem_childLeaves.mpr ⟨_, rfl⟩⟩
  | .node _ _ sub, h, some ⟨i, v⟩, j, hj => by
    obtain ⟨x, hx⟩ := childLeaves_nonempty_of_isRegular hk (h.2 i) v j hj
    exact ⟨⟨i, x⟩, mem_childLeaves.mpr (List.cons_prefix_cons.mpr ⟨rfl, mem_childLeaves.mp hx⟩)⟩

lemma card_leaf_eq_of_isRegular {k : ℕ} (hk : 0 < k) :
    ∀ {T : PlantedTree α}, IsRegular k T →
      Fintype.card T.Leaf = 1 + (k - 1) * Fintype.card (InternalVertex T)
  | .leaf _, _ => by
    rw [show Fintype.card (InternalVertex (.leaf _ : PlantedTree α)) = Fintype.card Empty from rfl]
    simp [Fintype.card_unique]
  | .node a _ sub, h => by
    obtain ⟨rfl, h⟩ := h
    rw [show Fintype.card (PlantedTree.node a _ sub).Leaf =
        Fintype.card (Σ i, (sub i).Leaf) from Fintype.card_congr (Equiv.refl _),
      show Fintype.card (InternalVertex (.node a _ sub)) =
        Fintype.card (Option (Σ i, InternalVertex (sub i))) from Fintype.card_congr (Equiv.refl _),
      Fintype.card_option, Fintype.card_sigma, Fintype.card_sigma]
    simp only [fun i => card_leaf_eq_of_isRegular hk (h i), sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← mul_sum]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simp only [Nat.add_sub_cancel]
    ring

/-- **Number of leaves of a k-regular planted tree.** Let $k \ge 1$ and let $T$ be a $k$-regular
planted tree: a root $\circ$ joined by a single edge to the rest of the tree, in which every vertex
other than $\circ$ that is not a leaf has exactly $k$ children. If $L$ is its set of leaves and $I$
its set of internal vertices, $\circ$ and the other vertices that are not leaves, then
$|L| = 1 + (k - 1)(|I| - 1)$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Section 2, p. 4, which takes $k \ge 2$. -/
theorem card_leaf_of_isRegular {k : ℕ} (hk : 0 < k) {T : PlantedTree α} (hT : IsRegular k T) :
    Fintype.card T.Leaf = 1 + (k - 1) * (Fintype.card (Option (InternalVertex T)) - 1) := by
  rw [Fintype.card_option, Nat.add_sub_cancel, card_leaf_eq_of_isRegular hk hT]

lemma card_haarIndex_of_isRegular {k : ℕ} {T : PlantedTree α} (hT : IsRegular k T) :
    Fintype.card (HaarIndex T) = 1 + (k - 1) * Fintype.card (InternalVertex T) := by
  rw [show Fintype.card (HaarIndex T) =
      Fintype.card (Option (Σ v : InternalVertex T, Finset.Ico 1 (arity T v))) from rfl,
    Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_coe, Nat.card_Ico, arity_eq_of_isRegular hT, sum_const, card_univ,
    smul_eq_mul]
  ring

/-! ### Orthonormality -/

-- The value of the wavelet `(v, n)` on the leaves below the `i`-th child of `v`.
private noncomputable def childValue (T : PlantedTree α) (v : InternalVertex T) (n i : ℕ) : ℝ :=
  (if i < n then √((childLeaves T v n).card / (((range n).biUnion (childLeaves T v)).card *
      ((range n).biUnion (childLeaves T v) ∪ childLeaves T v n).card)) else 0) -
    (if i = n then √(((range n).biUnion (childLeaves T v)).card / ((childLeaves T v n).card *
      ((range n).biUnion (childLeaves T v) ∪ childLeaves T v n).card)) else 0)

private lemma haarWavelet_some_of_prefix {T : PlantedTree α} {v : InternalVertex T}
    {n : Finset.Ico 1 (arity T v)} {x : T.Leaf} {i : ℕ}
    (hx : edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T x)) :
    haarWavelet T (some ⟨v, n⟩) x = childValue T v n i := by
  rw [haarWavelet_some_apply]
  simp only [mem_lower_iff hx, mem_childLeaves_iff hx]
  rfl

private lemma exists_prefix_of_haarWavelet_ne_zero {T : PlantedTree α} {v : InternalVertex T}
    {n : Finset.Ico 1 (arity T v)} {x : T.Leaf} (hx : haarWavelet T (some ⟨v, n⟩) x ≠ 0) :
    ∃ i, edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (leafEdge T x) := by
  by_contra h
  push Not at h
  exact hx (haarWavelet_some_eq_zero h)

private lemma sum_mul_eq_zero_of_const {ι : Type*} [Fintype ι] {f g : ι → ℝ} (c : ℝ)
    (h : ∀ x, f x ≠ 0 → g x = c) (hf : ∑ x, f x = 0) : ∑ x, f x * g x = 0 := by
  calc ∑ x, f x * g x = ∑ x, f x * c := sum_congr rfl fun x _ => by
        by_cases hx : f x = 0
        · simp [hx]
        · rw [h x hx]
    _ = 0 := by rw [← sum_mul, hf, zero_mul]

-- Two wavelets at the same internal vertex are orthogonal.
private lemma sum_mul_haarWavelet_of_lt {T : PlantedTree α} {v : InternalVertex T}
    {n m : Finset.Ico 1 (arity T v)} (hnm : (n : ℕ) < m) :
    ∑ x, haarWavelet T (some ⟨v, n⟩) x * haarWavelet T (some ⟨v, m⟩) x = 0 := by
  refine sum_mul_eq_zero_of_const (childValue T v m 0) (fun x hx => ?_)
    (sum_haarWavelet_some T v n)
  obtain ⟨i, hi⟩ := exists_prefix_of_haarWavelet_ne_zero hx
  rw [haarWavelet_some_of_prefix hi] at hx
  rw [haarWavelet_some_of_prefix hi]
  have hm1 := (Finset.mem_Ico.mp m.2).1
  have hin : i ≤ n := by
    by_contra h
    simp [childValue, show ¬ i < n by omega, show i ≠ n by omega] at hx
  simp [childValue, show i < m by omega, show (0 : ℕ) < m by omega, show i ≠ m by omega,
    show (0 : ℕ) ≠ m by omega]

-- A wavelet at `v` is orthogonal to the wavelets at the vertices below `v`.
private lemma sum_mul_haarWavelet_of_prefix {T : PlantedTree α} {v w : InternalVertex T}
    {n : Finset.Ico 1 (arity T v)} {m : Finset.Ico 1 (arity T w)} {i : ℕ}
    (hi : edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (vertexEdge T w)) :
    ∑ x, haarWavelet T (some ⟨w, m⟩) x * haarWavelet T (some ⟨v, n⟩) x = 0 := by
  refine sum_mul_eq_zero_of_const (childValue T v n i) (fun x hx => ?_)
    (sum_haarWavelet_some T w m)
  obtain ⟨j, hj⟩ := exists_prefix_of_haarWavelet_ne_zero hx
  exact haarWavelet_some_of_prefix (hi.trans ((List.prefix_append _ _).trans hj))

private lemma sum_sq_haarWavelet_some {k : ℕ} (hk : 0 < k) {T : PlantedTree α}
    (hT : IsRegular k T) (v : InternalVertex T) (n : Finset.Ico 1 (arity T v)) :
    ∑ x, haarWavelet T (some ⟨v, n⟩) x * haarWavelet T (some ⟨v, n⟩) x = 1 := by
  have hn := Finset.mem_Ico.mp n.2
  simp only [haarWavelet_some_apply]
  set A := (range (n : ℕ)).biUnion (childLeaves T v)
  set B := childLeaves T v n
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, mem_biUnion, mem_range, childLeaves, mem_filter, mem_univ, true_and] at hxA
    obtain ⟨j, hj, hjx⟩ := hxA
    rw [mem_childLeaves_iff hjx] at hxB
    omega
  have hA : (0 : ℝ) < A.card := by
    have : (childLeaves T v 0).Nonempty :=
      childLeaves_nonempty_of_isRegular hk hT v 0 (by omega)
    exact_mod_cast (this.mono (Finset.subset_biUnion_of_mem _ (by simp; omega))).card_pos
  have hB : (0 : ℝ) < B.card := by
    exact_mod_cast (childLeaves_nonempty_of_isRegular hk hT v n (by omega)).card_pos
  have hcard : ((A ∪ B).card : ℝ) = A.card + B.card := by
    rw [card_union_of_disjoint hdisj]; push_cast; ring
  have hsq : ∀ x, ((if x ∈ A then √(B.card / (A.card * (A ∪ B).card)) else 0) -
      (if x ∈ B then √(A.card / (B.card * (A ∪ B).card)) else 0)) *
      ((if x ∈ A then √(B.card / (A.card * (A ∪ B).card)) else 0) -
      (if x ∈ B then √(A.card / (B.card * (A ∪ B).card)) else 0)) =
      (if x ∈ A then (B.card : ℝ) / (A.card * (A ∪ B).card) else 0) +
      (if x ∈ B then (A.card : ℝ) / (B.card * (A ∪ B).card) else 0) := by
    intro x
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      simp only [hxA, hxB, ↓reduceIte, sub_zero, add_zero]
      rw [Real.mul_self_sqrt (by positivity)]
    · by_cases hxB : x ∈ B
      · simp only [hxA, hxB, ↓reduceIte, zero_sub, neg_mul_neg, zero_add]
        rw [Real.mul_self_sqrt (by positivity)]
      · simp [hxA, hxB]
  rw [sum_congr rfl fun x _ => hsq x, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter,
    univ_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
  field_simp
  ring

private lemma sum_sq_haarWavelet_none {k : ℕ} (hk : 0 < k) {T : PlantedTree α}
    (hT : IsRegular k T) :
    ∑ x, haarWavelet T none x * haarWavelet T none x = 1 := by
  have : (0 : ℝ) < Fintype.card T.Leaf := by
    have := nonempty_leaf_of_isRegular hk hT
    exact_mod_cast Fintype.card_pos
  simp only [haarWavelet, sum_const, card_univ, nsmul_eq_mul]
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt this.le]
  field_simp

theorem orthonormal_haarWavelet {k : ℕ} (hk : 0 < k) {T : PlantedTree α} (hT : IsRegular k T) :
    Orthonormal ℝ fun a => WithLp.toLp 2 (haarWavelet T a) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  simp_rw [mul_comm (haarWavelet T b _)]
  split_ifs with hab
  · subst hab
    rcases a with _ | ⟨v, n⟩
    · exact sum_sq_haarWavelet_none hk hT
    · exact sum_sq_haarWavelet_some hk hT v n
  rcases a with _ | ⟨v, n⟩ <;> rcases b with _ | ⟨w, m⟩
  · exact absurd rfl hab
  · rw [sum_congr rfl fun x _ => by rw [haarWavelet_none_apply], ← mul_sum,
      sum_haarWavelet_some, mul_zero]
  · rw [sum_congr rfl fun x _ => by rw [haarWavelet_none_apply], ← sum_mul,
      sum_haarWavelet_some, zero_mul]
  · by_cases hvw : v = w
    · subst hvw
      have hnm : n ≠ m := fun h => hab (h ▸ rfl)
      rcases lt_or_gt_of_ne (fun h : (n : ℕ) = m => hnm (Subtype.ext h)) with h | h
      · exact sum_mul_haarWavelet_of_lt h
      · simp_rw [mul_comm (haarWavelet T (some ⟨v, n⟩) _)]
        exact sum_mul_haarWavelet_of_lt h
    · have hpne : edgeAddr T (vertexEdge T v) ≠ edgeAddr T (vertexEdge T w) :=
        fun h => hvw (vertexEdge_injective T (edgeAddr_injective T h))
      by_cases hvw' : edgeAddr T (vertexEdge T v) <+: edgeAddr T (vertexEdge T w)
      · obtain ⟨i, hi⟩ : ∃ i, edgeAddr T (vertexEdge T v) ++ [i] <+: edgeAddr T (vertexEdge T w) :=
          ⟨_, List.concat_get_prefix hvw' (lt_of_le_of_ne hvw'.length_le
            fun h => hpne (hvw'.eq_of_length h))⟩
        simp_rw [mul_comm (haarWavelet T (some ⟨v, n⟩) _)]
        exact sum_mul_haarWavelet_of_prefix hi
      by_cases hwv : edgeAddr T (vertexEdge T w) <+: edgeAddr T (vertexEdge T v)
      · obtain ⟨i, hi⟩ : ∃ i, edgeAddr T (vertexEdge T w) ++ [i] <+: edgeAddr T (vertexEdge T v) :=
          ⟨_, List.concat_get_prefix hwv (lt_of_le_of_ne hwv.length_le
            fun h => hpne (hwv.eq_of_length h).symm)⟩
        exact sum_mul_haarWavelet_of_prefix hi
      refine sum_eq_zero fun x _ => ?_
      by_contra hx
      obtain ⟨i, hi⟩ := exists_prefix_of_haarWavelet_ne_zero (left_ne_zero_of_mul hx)
      obtain ⟨j, hj⟩ := exists_prefix_of_haarWavelet_ne_zero (right_ne_zero_of_mul hx)
      rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hi)
        ((List.prefix_append _ _).trans hj) with h | h
      · exact hvw' h
      · exact hwv h

/-- **The Haar-like wavelets of a k-regular planted tree form an orthonormal basis.** Let
$k \ge 1$ and let $T$ be a $k$-regular planted tree (a root $\circ$ joined by a single edge to the
rest of the tree, every other vertex that is not a leaf having exactly $k$ children, in order) with
leaf set $L$, and write $L(w)$ for the set of the leaves below a vertex $w$. The Haar-like wavelets

$$\phi_\circ \equiv |L|^{-1/2}, \qquad
\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} -
\sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})},$$

one $\phi_{v,n}$ for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_k$, and each integer $1 \le n < k$, where $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$
and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$, form an orthonormal basis of the space $\mathbb R^L$ of
the real functions on $L$ with the inner product $\langle f, g \rangle = \sum_{i \in L} f(i)\,g(i)$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Section 2, p. 4, which takes $k \ge 2$. -/
theorem exists_orthonormalBasis_haarWavelet {k : ℕ} (hk : 0 < k) {T : PlantedTree α}
    (hT : IsRegular k T) :
    ∃ b : OrthonormalBasis (HaarIndex T) ℝ (EuclideanSpace ℝ T.Leaf),
      ∀ a, b a = WithLp.toLp 2 (haarWavelet T a) := by
  have hon := orthonormal_haarWavelet hk hT
  have hcard : Fintype.card (HaarIndex T) = Module.finrank ℝ (EuclideanSpace ℝ T.Leaf) := by
    rw [finrank_euclideanSpace, card_haarIndex_of_isRegular hT, card_leaf_eq_of_isRegular hk hT]
  have : Nonempty (HaarIndex T) := ⟨none⟩
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun a => WithLp.toLp 2 (haarWavelet T a)) := by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank hon hcard,
      (basisOfOrthonormalOfCardEqFinrank hon hcard).span_eq]
  exact ⟨OrthonormalBasis.mk hon hsp, fun a => congrFun (OrthonormalBasis.coe_mk hon hsp) a⟩

/-! ### The sparsity bound -/

lemma haarMatrix_transpose_mul_phylogeneticCovariance_mul_haarMatrix_apply (T : PlantedTree α)
    (ℓ : T.Edge → ℝ) (a b : HaarIndex T) :
    ((haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T) a b =
      ∑ y, haarWavelet T a y * (phylogeneticCovariance T ℓ *ᵥ haarWavelet T b) y := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  simp only [transpose_apply, haarMatrix, Matrix.mul_apply, mulVec, dotProduct]

-- The internal vertex of a wavelet index, as an internal vertex (`none` is the root).
private def HaarIndex.node {T : PlantedTree α} : HaarIndex T → Option (InternalVertex T)
  | none => none
  | some ⟨v, _⟩ => some v

-- Two internal vertices lie on a common path from the root.
private def Comparable (T : PlantedTree α) :
    Option (InternalVertex T) → Option (InternalVertex T) → Prop
  | none, _ => True
  | _, none => True
  | some v, some w => edgeAddr T (vertexEdge T v) <+: edgeAddr T (vertexEdge T w) ∨
      edgeAddr T (vertexEdge T w) <+: edgeAddr T (vertexEdge T v)

private lemma comparable_of_haarWavelet_ne_zero {T : PlantedTree α} {a b : HaarIndex T}
    {y : T.Leaf} (ha : haarWavelet T a y ≠ 0) (hb : haarWavelet T b y ≠ 0) :
    Comparable T a.node b.node := by
  rcases a with _ | ⟨v, n⟩
  · trivial
  rcases b with _ | ⟨w, m⟩
  · trivial
  obtain ⟨i, hi⟩ := exists_prefix_of_haarWavelet_ne_zero ha
  obtain ⟨j, hj⟩ := exists_prefix_of_haarWavelet_ne_zero hb
  exact List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hi)
    ((List.prefix_append _ _).trans hj)

private lemma comparable_of_entry_ne_zero {T : PlantedTree α} {ℓ : T.Edge → ℝ}
    {a b : HaarIndex T}
    (h : ((haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T) a b ≠ 0) :
    Comparable T a.node b.node := by
  rw [haarMatrix_transpose_mul_phylogeneticCovariance_mul_haarMatrix_apply] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [phylogeneticCovariance_mulVec_haarWavelet_apply] at hy
  exact comparable_of_haarWavelet_ne_zero (left_ne_zero_of_mul hy)
    (right_ne_zero_of_mul (right_ne_zero_of_mul hy))

lemma exists_vertexEdge_of_prefix :
    ∀ (T : PlantedTree α) {e e' : T.Edge}, edgeAddr T e <+: edgeAddr T e' →
      edgeAddr T e ≠ edgeAddr T e' → ∃ v, vertexEdge T v = e
  | .leaf _, _, _, _, hne => absurd rfl hne
  | .node _ _ _, none, _, _, _ => ⟨none, rfl⟩
  | .node _ _ _, some ⟨i, e⟩, none, h, _ => by simp at h
  | .node _ _ sub, some ⟨i, e⟩, some ⟨j, e'⟩, h, hne => by
    simp only [edgeAddr_node_some, List.cons_prefix_cons] at h hne
    obtain ⟨hij, h⟩ := h
    obtain rfl : i = j := Fin.ext hij
    obtain ⟨v, hv⟩ := exists_vertexEdge_of_prefix (sub i) h (fun h' => hne (by rw [h']))
    exact ⟨some ⟨i, v⟩, by rw [vertexEdge_node_some, hv]⟩

-- Strict ancestry between internal vertices.
private def StrictlyAbove (T : PlantedTree α) :
    Option (InternalVertex T) → Option (InternalVertex T) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some v, some w => edgeAddr T (vertexEdge T v) <+: edgeAddr T (vertexEdge T w) ∧
      edgeAddr T (vertexEdge T v) ≠ edgeAddr T (vertexEdge T w)

private lemma not_strictlyAbove_none {T : PlantedTree α} (u : Option (InternalVertex T)) :
    ¬ StrictlyAbove T u none := by
  rcases u with _ | u <;> simp [StrictlyAbove]

private lemma strictlyAbove_none_some {T : PlantedTree α} (w : InternalVertex T) :
    StrictlyAbove T none (some w) := trivial

private lemma strictlyAbove_some_some {T : PlantedTree α} (v w : InternalVertex T) :
    StrictlyAbove T (some v) (some w) ↔
      edgeAddr T (vertexEdge T v) <+: edgeAddr T (vertexEdge T w) ∧
        edgeAddr T (vertexEdge T v) ≠ edgeAddr T (vertexEdge T w) := Iff.rfl

private lemma comparable_iff {T : PlantedTree α} {u v : Option (InternalVertex T)} :
    Comparable T u v ↔ u = v ∨ StrictlyAbove T u v ∨ StrictlyAbove T v u := by
  rcases u with _ | u <;> rcases v with _ | v
  · simp [Comparable]
  · simp [Comparable, StrictlyAbove]
  · simp [Comparable, StrictlyAbove]
  · simp only [Comparable, StrictlyAbove, Option.some.injEq]
    have hinj : edgeAddr T (vertexEdge T u) = edgeAddr T (vertexEdge T v) ↔ u = v :=
      ⟨fun h => vertexEdge_injective T (edgeAddr_injective T h), fun h => h ▸ rfl⟩
    constructor
    · rintro (h | h)
      · by_cases he : edgeAddr T (vertexEdge T u) = edgeAddr T (vertexEdge T v)
        · exact Or.inl (hinj.mp he)
        · exact Or.inr (Or.inl ⟨h, he⟩)
      · by_cases he : edgeAddr T (vertexEdge T v) = edgeAddr T (vertexEdge T u)
        · exact Or.inl (hinj.mp he.symm)
        · exact Or.inr (Or.inr ⟨h, he⟩)
    · rintro (rfl | h | h)
      · exact Or.inl (List.prefix_refl _)
      · exact Or.inl h.1
      · exact Or.inr h.1

private lemma not_strictlyAbove_and {T : PlantedTree α} {u v : Option (InternalVertex T)} :
    ¬ (StrictlyAbove T u v ∧ StrictlyAbove T v u) := by
  rcases u with _ | u <;> rcases v with _ | v <;> simp only [StrictlyAbove] <;> try tauto
  rintro ⟨⟨h1, h2⟩, h3, -⟩
  exact h2 (h1.eq_of_length (le_antisymm h1.length_le h3.length_le))

private lemma not_strictlyAbove_self {T : PlantedTree α} (u : Option (InternalVertex T)) :
    ¬ StrictlyAbove T u u := by
  rcases u with _ | u <;> simp [StrictlyAbove]

open scoped Classical in
private lemma card_strictlyAbove (T : PlantedTree α) (v : Option (InternalVertex T)) :
    #{u | StrictlyAbove T u v} = #{e | IsAbove T e (v.map (vertexEdge T))} := by
  rcases v with _ | w
  · rw [filter_false_of_mem fun u _ => not_strictlyAbove_none u, card_empty, eq_comm,
      card_eq_zero, filter_eq_empty_iff]
    exact fun e _ h => h
  have hsplit : #{u | StrictlyAbove T u (some w)} =
      1 + #{x : InternalVertex T | StrictlyAbove T (some x) (some w)} := by
    rw [show (univ.filter fun u => StrictlyAbove T u (some w)) =
        insert none ((univ.filter fun x : InternalVertex T => StrictlyAbove T (some x) (some w)).map
          Function.Embedding.some) by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_map,
        Function.Embedding.some_apply]
      rcases u with _ | u
      · simp [strictlyAbove_none_some]
      · simp]
    rw [card_insert_of_notMem (by simp), card_map, add_comm]
  have hedge : #{e | IsAbove T e (some (vertexEdge T w))} =
      1 + #{e | edgeAddr T e <+: edgeAddr T (vertexEdge T w) ∧
        edgeAddr T e ≠ edgeAddr T (vertexEdge T w)} := by
    rw [show (univ.filter fun e => IsAbove T e (some (vertexEdge T w))) =
        insert (vertexEdge T w) (univ.filter fun e => edgeAddr T e <+: edgeAddr T (vertexEdge T w) ∧
          edgeAddr T e ≠ edgeAddr T (vertexEdge T w)) by
      ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro h
        by_cases he : e = vertexEdge T w
        · exact Or.inl he
        · exact Or.inr ⟨h, fun h' => he (edgeAddr_injective T h')⟩
      · rintro (rfl | h)
        · exact List.prefix_refl _
        · exact h.1]
    rw [card_insert_of_notMem (by simp), add_comm]
  rw [Option.map_some, hsplit, hedge]
  congr 1
  refine card_nbij (vertexEdge T) (fun x hx => ?_) (fun x _ y _ h => vertexEdge_injective T h)
    (fun e he => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, strictlyAbove_some_some] at hx
    simpa using hx
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    obtain ⟨x, rfl⟩ := exists_vertexEdge_of_prefix T he.1 he.2
    exact ⟨x, by simpa [strictlyAbove_some_some] using he, rfl⟩

open scoped Classical in
private lemma sum_comparable (T : PlantedTree α) :
    ∑ u : Option (InternalVertex T), ∑ v : Option (InternalVertex T),
      (if Comparable T u v then 1 else 0 : ℕ) =
      Fintype.card (Option (InternalVertex T)) + 2 * internalPathLength T := by
  have hterm : ∀ u v : Option (InternalVertex T), (if Comparable T u v then 1 else 0 : ℕ) =
      (if u = v then 1 else 0) + (if StrictlyAbove T u v then 1 else 0) +
        (if StrictlyAbove T v u then 1 else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp [comparable_iff, not_strictlyAbove_self]
    · by_cases h1 : StrictlyAbove T u v
      · have h2 : ¬ StrictlyAbove T v u := fun h2 => not_strictlyAbove_and ⟨h1, h2⟩
        simp [comparable_iff, huv, h1, h2]
      · by_cases h2 : StrictlyAbove T v u
        · simp [comparable_iff, huv, h1, h2]
        · simp [comparable_iff, huv, h1, h2]
  simp only [hterm, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    smul_eq_mul, mul_one]
  rw [sum_comm (f := fun u v => if StrictlyAbove T u v then 1 else 0)]
  simp only [sum_boole, card_strictlyAbove, internalPathLength, Nat.cast_id]
  ring

-- The number of wavelets at an internal vertex.
private def nodeWeight (T : PlantedTree α) : Option (InternalVertex T) → ℕ
  | none => 1
  | some v => arity T v - 1

private lemma sum_haarIndex_node {T : PlantedTree α} (F : Option (InternalVertex T) → ℕ) :
    ∑ a : HaarIndex T, F a.node = ∑ u, nodeWeight T u * F u := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sigma]
  simp [HaarIndex.node, nodeWeight, sum_const, Nat.card_Ico]

private lemma nodeWeight_le {k : ℕ} (hk : 2 ≤ k) {T : PlantedTree α} (hT : IsRegular k T)
    (u : Option (InternalVertex T)) : nodeWeight T u ≤ k - 1 := by
  rcases u with _ | v
  · simp only [nodeWeight]; omega
  · simp [nodeWeight, arity_eq_of_isRegular hT v]

open scoped Classical in
private lemma card_entry_ne_zero_le {k : ℕ} (hk : 2 ≤ k) {T : PlantedTree α} (hT : IsRegular k T)
    (ℓ : T.Edge → ℝ) :
    #{p : HaarIndex T × HaarIndex T |
        ((haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T) p.1 p.2 ≠ 0} ≤
      (k - 1) ^ 2 * (Fintype.card (Option (InternalVertex T)) + 2 * internalPathLength T) := by
  calc #{p : HaarIndex T × HaarIndex T |
          ((haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T) p.1 p.2 ≠ 0}
      ≤ #{p : HaarIndex T × HaarIndex T | Comparable T p.1.node p.2.node} := by
        refine card_le_card fun p hp => ?_
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact comparable_of_entry_ne_zero hp
    _ = ∑ a : HaarIndex T, ∑ b : HaarIndex T,
          (if Comparable T a.node b.node then 1 else 0 : ℕ) := by
        rw [card_filter, Fintype.sum_prod_type]
    _ = ∑ u, ∑ v, nodeWeight T u * nodeWeight T v *
          (if Comparable T u v then 1 else 0 : ℕ) := by
        simp only [fun a : HaarIndex T => sum_haarIndex_node
          (fun v => if Comparable T a.node v then 1 else 0)]
        rw [sum_haarIndex_node (fun u => ∑ v, nodeWeight T v *
          (if Comparable T u v then 1 else 0 : ℕ))]
        simp only [mul_sum, mul_assoc]
    _ ≤ ∑ u, ∑ v, (k - 1) * (k - 1) * (if Comparable T u v then 1 else 0 : ℕ) := by
        gcongr with u _ v _ <;> exact nodeWeight_le hk hT _
    _ = (k - 1) ^ 2 * (Fintype.card (Option (InternalVertex T)) + 2 * internalPathLength T) := by
        rw [← sum_comparable]
        simp only [← mul_sum]
        ring

/-- **Sparsity bound for k-regular covariance matrices transformed by the Haar-like matrix.** Let
$k \ge 2$ and let $T$ be a $k$-regular planted tree (a root $\circ$ joined by a single edge to the
rest of the tree, every other vertex that is not a leaf having exactly $k$ children, in order) with
leaf set $L$ and real edge lengths $\ell(e)$. Let $C$ be its phylogenetic covariance matrix
($C(i, j)$ is the sum of $\ell(e)$ over the edges $e$ on both paths from $\circ$ to the leaves $i$
and $j$), $\Phi$ the matrix whose columns are its Haar-like wavelets, and $\zeta$ the fraction of
vanishing entries of $\Phi^\top C \Phi$. The Haar-like wavelets of $T$ are the constant function
$|L|^{-1/2}$ and, for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_k$, and each $1 \le n < k$, the function equal to
$\sqrt{|L(v_{n+1})| / (|L_{v,n}|\,|L^+_{v,n}|)}$ on $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$, to
$-\sqrt{|L_{v,n}| / (|L(v_{n+1})|\,|L^+_{v,n}|)}$ on $L(v_{n+1})$ and to $0$ elsewhere, where
$L(w)$ is the set of the leaves below $w$ and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$. If $I$ is
the set of internal vertices of $T$, $\circ$ and the other vertices that are not leaves, and
$\mathrm{IPL}(T) = \sum_{v \in I} \mathrm{depth}(v)$ its internal path length,
$\mathrm{depth}(v)$ being the number of edges between $v$ and $\circ$, then

$$1 - \zeta \le \frac{(k-1)^2}{|I|} + 2(k-1)^2\,\frac{\mathrm{IPL}(T)}{|I|^2}.$$

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Theorem 3.1, pp. 6–7, which takes the edge lengths in
$\mathbb R_+$. -/
theorem one_sub_vanishingFraction_le {k : ℕ} (hk : 2 ≤ k) {T : PlantedTree α}
    (hT : IsRegular k T) (ℓ : T.Edge → ℝ) :
    1 - vanishingFraction T ℓ ≤
      ((k : ℝ) - 1) ^ 2 / Fintype.card (Option (InternalVertex T)) +
        2 * ((k : ℝ) - 1) ^ 2 * internalPathLength T /
          (Fintype.card (Option (InternalVertex T)) : ℝ) ^ 2 := by
  classical
  set N := Fintype.card (HaarIndex T) with hN
  set I := Fintype.card (Option (InternalVertex T)) with hI
  have hNI : I ≤ N := by
    rw [hN, hI, card_haarIndex_of_isRegular hT, Fintype.card_option]
    have : Fintype.card (InternalVertex T) ≤ (k - 1) * Fintype.card (InternalVertex T) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hI0 : 0 < I := by rw [hI, Fintype.card_option]; omega
  set M := (haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (HaarIndex T × HaarIndex T))) (fun p => M p.1 p.2 = 0)
  rw [card_univ, Fintype.card_prod, ← hN] at hsplit
  have hbound := card_entry_ne_zero_le hk hT ℓ
  have hfrac : 1 - vanishingFraction T ℓ =
      (#{p : HaarIndex T × HaarIndex T | M p.1 p.2 ≠ 0} : ℝ) / (N : ℝ) ^ 2 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hI0.trans_le hNI
    rw [vanishingFraction, ← hN, eq_div_iff (by positivity), sub_mul, one_mul,
      div_mul_cancel₀ _ (by positivity)]
    have : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
    rw [← this, ← hsplit]
    push_cast
    ring
  rw [hfrac]
  have hI0' : (0 : ℝ) < I := by exact_mod_cast hI0
  have hNI' : (I : ℝ) ≤ N := by exact_mod_cast hNI
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  calc (#{p : HaarIndex T × HaarIndex T | M p.1 p.2 ≠ 0} : ℝ) / (N : ℝ) ^ 2
      ≤ (((k - 1) ^ 2 * (I + 2 * internalPathLength T) : ℕ) : ℝ) / (N : ℝ) ^ 2 := by
        gcongr
    _ ≤ (((k - 1) ^ 2 * (I + 2 * internalPathLength T) : ℕ) : ℝ) / (I : ℝ) ^ 2 := by
        gcongr
    _ = ((k : ℝ) - 1) ^ 2 / I + 2 * ((k : ℝ) - 1) ^ 2 * internalPathLength T / (I : ℝ) ^ 2 := by
        push_cast
        rw [hk1]
        field_simp

lemma vanishingFraction_le_one (T : PlantedTree α) (ℓ : T.Edge → ℝ) :
    vanishingFraction T ℓ ≤ 1 := by
  classical
  have hN : (0 : ℝ) < Fintype.card (HaarIndex T) := by
    have : Nonempty (HaarIndex T) := ⟨none⟩
    exact_mod_cast Fintype.card_pos
  rw [vanishingFraction, div_le_one (by positivity)]
  have h := card_le_univ (univ.filter fun p : HaarIndex T × HaarIndex T =>
    ((haarMatrix T)ᵀ * phylogeneticCovariance T ℓ * haarMatrix T) p.1 p.2 = 0)
  rw [Fintype.card_prod] at h
  calc (_ : ℝ) ≤ ((Fintype.card (HaarIndex T) * Fintype.card (HaarIndex T) : ℕ) : ℝ) := by
        exact_mod_cast h
    _ = _ := by push_cast; ring

/-- **Haar-like sparsification for trees of small internal path length.** Let $k \ge 2$ and let
$(T_m)$ be a sequence of $k$-regular planted trees (a root $\circ$ joined by a single edge to the
rest of the tree, every other vertex that is not a leaf having exactly $k$ children, in order) with
real edge lengths $\ell_m$. Write $I_m$ for the set of internal vertices of $T_m$ ($\circ$ and the
other vertices that are not leaves), $\mathrm{IPL}(T_m)$ for the sum of the numbers of edges
between these vertices and $\circ$, and $\zeta_m$ for the fraction of vanishing entries of
$\Phi_m^\top C_m \Phi_m$, where $C_m$ is the phylogenetic covariance matrix of $T_m$ with the edge
lengths $\ell_m$ ($C_m(i, j)$ is the sum of $\ell_m(e)$ over the edges $e$ on both paths from
$\circ$ to the leaves $i$ and $j$) and $\Phi_m$ the matrix whose columns are the Haar-like
wavelets of $T_m$. With $L$ the leaf set of $T_m$, these wavelets are the constant function
$|L|^{-1/2}$ and, for each vertex $v \ne \circ$ that is not a leaf, with children
$v_1, \dots, v_k$, and each $1 \le n < k$, the function equal to
$\sqrt{|L(v_{n+1})| / (|L_{v,n}|\,|L^+_{v,n}|)}$ on $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$, to
$-\sqrt{|L_{v,n}| / (|L(v_{n+1})|\,|L^+_{v,n}|)}$ on $L(v_{n+1})$ and to $0$ elsewhere, where
$L(w)$ is the set of the leaves below $w$ and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$. If
$|I_m| \to \infty$ and $\mathrm{IPL}(T_m)/|I_m|^2 \to 0$, then $\zeta_m \to 1$.

Source: S. Svihla and M. E. Lladser, *Sparsification of Phylogenetic Covariance Matrices of
k-Regular Trees*, arXiv:2405.17847v1 (2024), Corollary 3.1, p. 7, which states it as the number of
vertices tends to infinity, for edge lengths in $\mathbb R_+$. -/
theorem tendsto_vanishingFraction_one {k : ℕ} (hk : 2 ≤ k) (T : ℕ → PlantedTree α)
    (ℓ : ∀ m, (T m).Edge → ℝ) (hT : ∀ m, IsRegular k (T m))
    (hI : Tendsto (fun m => Fintype.card (Option (InternalVertex (T m)))) atTop atTop)
    (hIPL : Tendsto (fun m => (internalPathLength (T m) : ℝ) /
      (Fintype.card (Option (InternalVertex (T m))) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => vanishingFraction (T m) (ℓ m)) atTop (𝓝 1) := by
  have hI' : Tendsto (fun m => (Fintype.card (Option (InternalVertex (T m))) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hI
  have hb : Tendsto (fun m => ((k : ℝ) - 1) ^ 2 / Fintype.card (Option (InternalVertex (T m))) +
      2 * ((k : ℝ) - 1) ^ 2 * internalPathLength (T m) /
        (Fintype.card (Option (InternalVertex (T m))) : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ((k : ℝ) - 1) ^ 2)).div_atTop hI'
    have h2 := hIPL.const_mul (2 * ((k : ℝ) - 1) ^ 2)
    simp only [mul_zero] at h2
    simpa [mul_div_assoc] using h1.add h2
  have hlow : Tendsto (fun m => 1 -
      (((k : ℝ) - 1) ^ 2 / Fintype.card (Option (InternalVertex (T m))) +
      2 * ((k : ℝ) - 1) ^ 2 * internalPathLength (T m) /
        (Fintype.card (Option (InternalVertex (T m))) : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun m => ?_)
    (fun m => vanishingFraction_le_one (T m) (ℓ m))
  have := one_sub_vanishingFraction_le hk (hT m) (ℓ m)
  linarith

/-! ### Finitely many shapes -/

lemma card_option_internalVertex_node (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) :
    Fintype.card (Option (InternalVertex (.node a k sub))) =
      2 + ∑ i, Fintype.card (InternalVertex (sub i)) := by
  rw [Fintype.card_option, show Fintype.card (InternalVertex (.node a k sub)) =
      Fintype.card (Option (Σ i, InternalVertex (sub i))) from Fintype.card_congr (Equiv.refl _),
    Fintype.card_option, Fintype.card_sigma]
  ring

lemma regularShapes_finite (k N : ℕ) : (regularShapes k N).Finite := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hsub : regularShapes k N ⊆ {PlantedTree.leaf ()} ∪
      (fun sub => PlantedTree.node () k sub) ''
        Set.pi Set.univ (fun _ : Fin k => ⋃ M ∈ range N, regularShapes k M) := by
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩, m, sub⟩) ⟨hreg, hcard⟩
    · exact Or.inl rfl
    · obtain ⟨rfl, hsub⟩ := hreg
      refine Or.inr ⟨sub, fun i _ => ?_, rfl⟩
      simp only [Set.mem_iUnion, mem_range]
      refine ⟨Fintype.card (Option (InternalVertex (sub i))), ?_, hsub i, rfl⟩
      rw [← hcard, card_option_internalVertex_node, Fintype.card_option]
      have := single_le_sum (f := fun j => Fintype.card (InternalVertex (sub j)))
        (fun j _ => Nat.zero_le _) (mem_univ i)
      omega
  refine ((Set.finite_singleton _).union (Set.Finite.image _ (Set.Finite.pi fun _ => ?_))).subset
    hsub
  exact (finite_toSet (range N)).biUnion fun M hM => ih M (by simpa using hM)

-- The finite set of the `k`-regular planted tree shapes with `N` internal vertices.
@[nolint docBlame]
noncomputable def regularShapeFinset (k N : ℕ) : Finset (PlantedTree Unit) :=
  (regularShapes_finite k N).toFinset

lemma mem_regularShapeFinset {k N : ℕ} {T : PlantedTree Unit} :
    T ∈ regularShapeFinset k N ↔ IsRegular k T ∧ Fintype.card (Option (InternalVertex T)) = N := by
  simp [regularShapeFinset, regularShapes]

end Domains.Biology.Phylogenetics.HaarLikeWavelets
