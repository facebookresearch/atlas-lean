/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.TwoLift
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Two-lifts of regular bipartite graphs

The projection of a two-lift onto its base graph is a homomorphism that maps the neighbors of
each vertex bijectively onto the neighbors of its image. So two-lifts keep regularity and
bipartiteness, and they double the number of vertices.

## Main declarations

* `SimpleGraph.EdgeLabeling.twoLift_locallyFinite`: the two-lift of a locally finite graph is
  locally finite.
* `SimpleGraph.EdgeLabeling.twoLift_isRegularOfDegree_isBipartite`: every two-lift of a
  `d`-regular bipartite graph is `d`-regular bipartite with twice as many vertices.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

namespace EdgeLabeling

-- The neighbors of `(v, i)` in the lift are the neighbors of `v`, each in the one layer
-- that the sign of its edge picks.
private def neighborSetEquiv (s : G.EdgeLabeling Bool) (x : V × Bool) :
    s.twoLift.neighborSet x ≃ G.neighborSet x.1 where
  toFun y := ⟨y.1.1, ((s.twoLift_adj x y.1).1 y.2).1⟩
  invFun w := ⟨(w.1, x.2 ^^ s.get x.1 w.1 w.2), (s.twoLift_adj _ _).2 ⟨w.2, by simp⟩⟩
  left_inv := by
    rintro ⟨⟨w, j⟩, hw⟩
    obtain ⟨h, hs⟩ := (s.twoLift_adj _ _).1 hw
    refine Subtype.ext (Prod.ext rfl ?_)
    change (x.2 ^^ s.get x.1 w _) = j
    rw [← hs]
    simp
  right_inv _ := rfl

-- The lift of a locally finite graph is locally finite: each vertex `(v, i)` has as many
-- neighbors as `v`.
@[no_expose] public instance twoLift_locallyFinite [G.LocallyFinite] (s : G.EdgeLabeling Bool) :
    s.twoLift.LocallyFinite :=
  fun x => Fintype.ofEquiv _ (neighborSetEquiv s x).symm

/-- **Two-lifts of regular bipartite graphs.** Let $G$ be a locally finite simple graph on a
vertex type $V$ that is $d$-regular and bipartite (two-colorable), and let $s$ be any signing of
$G$, with $2$-lift $\hat G_s$ (`SimpleGraph.EdgeLabeling.twoLift`). The local finiteness of
$\hat G_s$ is derived from that of $G$: each vertex $(v, i)$ has as many neighbors as $v$. Then
$\hat G_s$ is $d$-regular and bipartite, and its vertex type
$V \times \{\mathrm{false}, \mathrm{true}\}$ has twice as many elements as $V$, counted with
`Nat.card` (so both counts are $0$ when $V$ is infinite). The empty graph and $d = 0$ are
included.

Sources: [Y. Bilu and N. Linial, *Constructing expander graphs by 2-lifts and discrepancy vs.
spectral gap* (abstract, p. 1)][bilu2004expander] note that a $2$-lift of a graph on $n$
vertices has $2n$ vertices; the refereed version is [Y. Bilu and N. Linial, *Lifts, discrepancy
and nearly optimal spectral gap*, Combinatorica 26(5) (2006), pp. 495–519][bilu2006lifts] (not
read; unverified). [A. W. Marcus, D. A. Spielman and N. Srivastava, *Interlacing Families I:
Bipartite Ramanujan Graphs of All Degrees* (§2.2, p. 3; §2.3, p. 4; proof of Theorem 5.5,
p. 9)][marcus2014interlacing] use that a $2$-lift of a bipartite graph is bipartite (§2.2 and
the proof of Theorem 5.5), that taking a $2$-lift doubles the number of vertices of each degree
(§2.3), and that the $2$-lift of a $d$-regular bipartite graph is a $d$-regular bipartite graph
with twice as many vertices (proof of Theorem 5.5); the refereed version is [A. W. Marcus,
D. A. Spielman and N. Srivastava, *Interlacing families I: Bipartite Ramanujan graphs of all
degrees*, Annals of Mathematics 182(1) (2015), pp. 307–325][marcus2015interlacing] (not read;
unverified). The proof is derived here: the projection $(v, i) \mapsto v$ is a homomorphism onto
$G$, so a two-coloring of $G$ pulls back, and it maps the neighbors of each $(v, i)$ bijectively
onto the neighbors of $v$. -/
public theorem twoLift_isRegularOfDegree_isBipartite [G.LocallyFinite]
    (s : G.EdgeLabeling Bool) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hbip : G.IsBipartite) :
    s.twoLift.IsRegularOfDegree d ∧ s.twoLift.IsBipartite ∧
      Nat.card (V × Bool) = 2 * Nat.card V := by
  refine ⟨fun x => ?_, hbip.of_hom ⟨Prod.fst, fun h => h.1⟩, by simp [Nat.card_prod, mul_comm]⟩
  rw [← hreg x.1, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborSetEquiv s x)

end EdgeLabeling

end SimpleGraph
