# Spin-network states on a graph and under refinement

Use the [Ashtekar–Lewandowski measure](the-invariant-regular-probability-from-all-finite-holonomy-products.md) for $G=SU(2)$. Write $H=L^2(\overline{\mathcal A},\mu_{\mathrm{AL}})$. For a fixed graph $\gamma$ with edge set $E$ and vertex set $V$, let $H_\gamma$ be the pullback to $H$ of $L^2(G^E,\mu_H^{\otimes E})$ by edge evaluation. The vertex group $G^V$ acts by the endpoint gauge transformations.

**One graph.** Label each edge $e$ by an irreducible unitary representation $V_{j_e}$ of spin $j_e\in\{0,\tfrac12,1,\ldots\}$, one representative per equivalence class. At each vertex $v$, take an intertwiner from the tensor product of the incoming representations to that of the outgoing representations. An empty tensor product is $\mathbb C$. A spin-network state contracts the representation matrices of the edge holonomies with these vertex tensors. Baez gives a Hilbert space decomposition of $H_\gamma^{G^V}$ as the orthogonal sum over edge labels of the tensor products of the vertex intertwiner spaces. In this unitary identification, choosing an orthonormal basis in each intertwiner space gives an orthonormal basis of $H_\gamma^{G^V}$.

**All graphs.** Baez states that the spin-network states over embedded graphs have dense linear span in the gauge-invariant space $H^{\overline{\mathcal G}}$. Ashtekar and Lewandowski identify this space with $L^2(\overline{\mathcal A}/\overline{\mathcal G},q_*\mu_{\mathrm{AL}})$, where $q$ is the quotient map.

Graph presentations do not index an orthogonal family. In Baez's refinement rules, subdivision repeats the representation on both segments and inserts the identity intertwiner. Reversing an edge replaces its representation by the dual with the corresponding identification of the endpoint tensors.

**Reduced graph spaces.** Ashtekar and Lewandowski use geometric graphs for their orthogonal decomposition of $H$. Edge orientations are choices of coordinates, not distinct indices. They also allow embedded circles with one marked vertex or none. For an unmarked circle the variable is a conjugacy class in $G$, not a group element. A graph refines another if each old edge is a concatenation of edges in the refinement, with orientations chosen along the path. For this graph family they take $H'_\gamma$ to be the part of $H_\gamma$ orthogonal to the spaces of all strictly smaller graphs. Their orthogonal sum is $H=\bigoplus_\gamma H'_\gamma$. This decomposition does not specify a basis.

## Depends on

- [The invariant regular probability from all finite holonomy products](the-invariant-regular-probability-from-all-finite-holonomy-products.md)

## Proof depends on

None.

## Expansion

- The Peter–Weyl decomposition for $SU(2)$, the normalization of contracted matrix coefficients and the invariant tensors at each vertex.
- A nonredundant orthonormal basis of the gauge-invariant space: positive edge spins, the constant $1$ on the empty graph, orientation conventions and the removal of redundant subdivisions at bivalent vertices on an analytic edge.
- The holonomy–flux algebra, its flux operators, their role in the [area spectrum](../spin-networks-and-loop-variables/loop-quantum-gravity-area-spectrum.md) and the hypotheses for uniqueness of a diffeomorphism-invariant state or cyclic representation.

## Sources

- J. C. Baez, [*Spin Network States in Gauge Theory*](https://arxiv.org/pdf/gr-qc/9411007v1), arXiv:gr-qc/9411007v1 (1994), §2, Lemma 3 and the paragraph following it for the fixed-graph basis, Lemma 4, cases 3 and 4 of its proof for subdivision and reversal, and §4, Theorem 1 for the global span.
- A. Ashtekar and J. Lewandowski, [*Background independent quantum gravity: a status report*](https://arxiv.org/pdf/gr-qc/0404018v2), arXiv:gr-qc/0404018v2 (2004), §IV.B, opening paragraph and notes 13 and 15, for the graph order and circles; §IV.B.2, (4.20) and (4.22)–(4.23), for orientations and fixed-graph spaces; §IV.C.3, (4.45)–(4.46) and footnote 21, for reduced graph spaces and the distinction between decomposition and basis; §VI.A, the description of the Gauss constraint kernel and quotient measure; §IV.C.4, (4.51), and the closing discussion of §IV after (4.55) for flux and representation questions.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §32.6 (not read; unverified).
