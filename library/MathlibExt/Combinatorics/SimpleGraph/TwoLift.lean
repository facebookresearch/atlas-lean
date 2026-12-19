/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.ExpectedSignedCharpoly

/-!
# Two-lifts of a graph by a signing

A signing labels each edge of a simple graph with a sign. Its two-lift doubles every vertex
into a fiber of two copies and every edge into two edges, which join equal copies for a
positive edge and opposite copies for a negative edge.

## Main declarations

* `SimpleGraph.EdgeLabeling.twoLift`: the two-lift of a graph by a signing.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Two-lift of a graph by a signing.** A signing of a simple graph $G = (V, E)$ is an edge
labeling $s : E \to \{\mathrm{false}, \mathrm{true}\}$, where `true` stands for the sign $-1$
and `false` for the sign $+1$. The signed adjacency matrix $A_s$ of the same signing,
`SimpleGraph.EdgeLabeling.signAdjMatrix`, has entry $+1$ at an edge $\{u, v\}$ labelled
`false`, entry $-1$ at an edge labelled `true`, and $0$ at every nonedge, the diagonal included.
The $2$-lift $\hat G_s$ has vertex set
$V \times \{\mathrm{false}, \mathrm{true}\}$, whose two layers stand for $0$ and $1$, and
$(u, i)$ is adjacent to $(v, j)$ exactly when $\{u, v\}$ is an edge and $i \oplus j$ (exclusive
or) is the label $s(\{u, v\})$. So each edge $\{u, v\}$ gives the two edges
$\{(u, i), (v, i)\}$ when its sign is $+1$ and the two edges $\{(u, i), (v, 1 - i)\}$ when its
sign is $-1$, and $\hat G_s$ has no other edges. Encoding the signs and the layers by booleans,
and adjacency by exclusive or, is this definition's convention.

Sources: [Y. Bilu and N. Linial, *Constructing expander graphs by 2-lifts and discrepancy vs.
spectral gap* (§2, p. 5)][bilu2004expander] define a signing, its signed adjacency matrix and
the $2$-lift associated with a signing; the refereed version is [Y. Bilu and N. Linial, *Lifts,
discrepancy and nearly optimal spectral gap*, Combinatorica 26(5) (2006),
pp. 495–519][bilu2006lifts] (not read; unverified). [A. W. Marcus, D. A. Spielman and
N. Srivastava, *Interlacing Families I: Bipartite Ramanujan Graphs of All Degrees* (§2.2,
pp. 2–3)][marcus2014interlacing] define the same $2$-lift, put signings in one-to-one
correspondence with $2$-lifts (sign $1$ for the edge pair $\{(u_0, v_0), (u_1, v_1)\}$, sign $-1$
for $\{(u_0, v_1), (u_1, v_0)\}$) and define the same signed adjacency matrix; the refereed
version is [A. W. Marcus, D. A. Spielman and N. Srivastava, *Interlacing families I: Bipartite
Ramanujan graphs of all degrees*, Annals of Mathematics 182(1) (2015),
pp. 307–325][marcus2015interlacing] (not read; unverified). -/
@[expose] public def EdgeLabeling.twoLift (s : G.EdgeLabeling Bool) : SimpleGraph (V × Bool) where
  Adj x y := ∃ h : G.Adj x.1 y.1, (x.2 ^^ y.2) = s.get x.1 y.1 h
  symm := ⟨fun x y ⟨h, hs⟩ => ⟨h.symm, by rw [EdgeLabeling.get_comm, Bool.xor_comm]; exact hs⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩

namespace EdgeLabeling

public theorem twoLift_adj (s : G.EdgeLabeling Bool) (x y : V × Bool) :
    s.twoLift.Adj x y ↔ ∃ h : G.Adj x.1 y.1, (x.2 ^^ y.2) = s.get x.1 y.1 h :=
  Iff.rfl

end EdgeLabeling

end SimpleGraph
