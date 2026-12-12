# Ashtekar–Lewandowski measure and orthonormal spin-network states

**Theorem (Ashtekar–Lewandowski; Baez).** The compact space of generalized $SU(2)$ connections on an analytic three-manifold carries a unique regular Borel probability measure inducing Haar measure on the holonomies of every graph; it is gauge and diffeomorphism invariant, and spin-network states form an orthonormal basis of its gauge-invariant $L^2$ space.

Setting. $\Sigma$ is a real-analytic three-manifold, $G = SU(2)$ with normalized Haar measure $\mu_H$. An **edge** is an embedded, oriented, analytic closed interval in $\Sigma$, and a **graph** $\gamma$ is a finite set of edges meeting at most in their endpoints (the **vertices**). Paths are finite compositions of edges, identified up to orientation-preserving reparametrization and retracing. A **generalized connection** is a map $\bar A$ assigning to each path $p$ an element $\bar A(p) \in G$ with $\bar A(p_1 p_2) = \bar A(p_1)\bar A(p_2)$ and $\bar A(p^{-1}) = \bar A(p)^{-1}$, with no continuity requirement. The set $\overline{\mathcal A}$ of generalized connections, with the coarsest topology making each map $\bar A \mapsto (\bar A(e_1), \dots, \bar A(e_n)) \in G^n$ continuous, is a compact Hausdorff space, the projective limit over graphs of the spaces $G^{E(\gamma)}$; smooth connections embed densely via their holonomies. A **generalized gauge transformation** is an arbitrary map $g : \Sigma \to G$, acting by $\bar A(p) \mapsto g(\text{target of } p)\, \bar A(p)\, g(\text{source of } p)^{-1}$; the group of them is $\overline{\mathcal G}$.

1. (The measure.) There is a unique regular Borel probability measure $\mu_{\mathrm{AL}}$ on $\overline{\mathcal A}$ such that for every graph $\gamma$ with edges $e_1, \dots, e_n$ and every continuous $f : G^n \to \mathbb{C}$,

    $$
    \int_{\overline{\mathcal A}} f\big(\bar A(e_1), \dots, \bar A(e_n)\big)\, d\mu_{\mathrm{AL}}(\bar A) = \int_{G^n} f(h_1, \dots, h_n)\, d\mu_H(h_1) \cdots d\mu_H(h_n) .
    $$

    It is invariant under the action of $\overline{\mathcal G}$ and of analytic diffeomorphisms of $\Sigma$.
2. (Spin networks.) A **spin network** $(\gamma, j, \iota)$ consists of a graph $\gamma$, a nonzero half-integer spin $j_e \in \{\tfrac12, 1, \tfrac32, \dots\}$ for each edge, and at each vertex $v$ an intertwiner $\iota_v$ from the tensor product of the representations of the incoming edges to that of the outgoing edges; graphs that differ by subdividing an edge at a bivalent vertex with trivial intertwiner are identified. Its state is $\Psi_{\gamma, j, \iota}(\bar A) = \bigotimes_e \pi_{j_e}(\bar A(e)) \cdot \bigotimes_v \iota_v$, the full contraction, with the $\pi_j$ the irreducible unitary representations of $SU(2)$. If, for each graph and spin labelling, the intertwiners run through an orthonormal basis of each space of invariants, with norms chosen so that $\|\Psi\| = 1$, then the states $\Psi_{\gamma, j, \iota}$, together with the constant function $1$ for the empty graph, form an orthonormal basis of the subspace of $\overline{\mathcal G}$-invariant functions in $L^2(\overline{\mathcal A}, \mu_{\mathrm{AL}})$, which is $L^2(\overline{\mathcal A/\mathcal G})$. States on different graphs are orthogonal.

## Depends on

- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)

## Proof depends on

- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)
- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: the groupoid of analytic paths and the graph-independence of the holonomy maps; the projective-limit construction of $\overline{\mathcal A}$ as the Gelfand spectrum of the holonomy $C^*$-algebra, with its compactness; consistency of the Haar push-forwards under subdivision and composition of edges, which yields $\mu_{\mathrm{AL}}$ by the Riesz–Markov theorem; invariance under gauge transformations and analytic diffeomorphisms; the Peter–Weyl theorem for $SU(2)$, which gives the orthonormal spin-network basis (Baez; Rovelli–Smolin); and the flux operators of the holonomy–flux algebra, used by the [area spectrum](../spin-networks-and-loop-variables/loop-quantum-gravity-area-spectrum.md). Lewandowski, Okołów, Sahlmann and Thiemann proved that $\mu_{\mathrm{AL}}$ gives the unique diffeomorphism-invariant state of the holonomy–flux algebra under their hypotheses. The construction is the kinematical arena of loop quantum gravity, a proposed quantum theory of gravity without experimental confirmation; this page states only the mathematics.

## Sources

- A. Ashtekar and J. Lewandowski, "Representation theory of analytic holonomy $C^*$-algebras", in J. C. Baez (ed.), *Knots and Quantum Gravity*, Oxford Lecture Series in Mathematics and its Applications 1, Oxford University Press, 1994.
- A. Ashtekar and J. Lewandowski, "Projective techniques and functional integration for gauge theories", *Journal of Mathematical Physics* 36 (1995), 2170–2191.
- J. C. Baez, "Spin network states in gauge theory", *Advances in Mathematics* 117 (1996), 253–272.
- C. Rovelli and L. Smolin, "Spin networks and quantum gravity", *Physical Review D* 52 (1995), 5743–5759. https://doi.org/10.1103/PhysRevD.52.5743
- A. Ashtekar and J. Lewandowski, "Background independent quantum gravity: a status report", *Classical and Quantum Gravity* 21 (2004), R53–R152. https://doi.org/10.1088/0264-9381/21/15/R01
- J. Lewandowski, A. Okołów, H. Sahlmann and T. Thiemann, "Uniqueness of diffeomorphism invariant states on holonomy-flux algebras", *Communications in Mathematical Physics* 267 (2006), 703–733.
- T. Thiemann, *Modern Canonical Quantum General Relativity*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 2007. https://doi.org/10.1017/CBO9780511755682
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §32.6 (spin networks).
