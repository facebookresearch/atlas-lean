# Ashtekar–Lewandowski measure on generalized connections

Let $\Sigma$ be an oriented real-analytic three-manifold and $G=SU(2)$ with normalized Haar measure $\mu_H$. Work on the trivial bundle in a fixed trivialization. For edge evaluations use graphs $\gamma$ with finitely many oriented, analytically embedded closed intervals meeting only at endpoints. Paths are finite concatenations of edges, up to orientation-preserving reparametrization and cancellation of retracings. A generalized connection $\bar A$ assigns group elements to paths, with no continuity assumption. If $p_1$ is traversed before $p_2$, the conventions are

$$
\bar A(p_2\circ p_1)=\bar A(p_2)\bar A(p_1),\qquad
\bar A(p^{-1})=\bar A(p)^{-1}.
$$

Write $\overline{\mathcal A}$ for the space of these assignments with the topology of pointwise convergence on edges. For an ordering $e_1,\ldots,e_n$ of the edges of $\gamma$, let $p_\gamma(\bar A)=(\bar A(e_1),\ldots,\bar A(e_n))$.

Ashtekar and Lewandowski describe $\overline{\mathcal A}$ as compact, with the holonomies of smooth connections dense in it. They give a regular Borel probability measure $\mu_{\mathrm{AL}}$ on this space. Baez characterizes the uniform generalized measure uniquely by the following graph integrals: for every such $\gamma$ and every continuous $f:G^n\to\mathbb C$,

$$
\int_{\overline{\mathcal A}} f(p_\gamma(\bar A))\,d\mu_{\mathrm{AL}}(\bar A)
=\int_{G^n} f\,d\mu_H^{\otimes n}.
$$

The prescription is independent of refinement of the graph. For the empty graph the product is a point with mass one. Ashtekar and Lewandowski state that the measure is invariant under analytic diffeomorphisms of $\Sigma$ and under the group $\overline{\mathcal G}$ of all maps $g:\Sigma\to G$. For an edge from $s$ to $t$ the gauge action is $(g\cdot\bar A)(e)=g(t)\bar A(e)g(s)^{-1}$.

## Depends on

- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)

## Proof depends on

- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Multiplicative shear preserves a product measure](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/multiplicative-shear-preserves-product-measure.md)
- [Second projection of a product measure](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/second-projection-of-a-product-measure.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Expansion

- The analytic path groupoid, common graph refinements and realization of arbitrary finite edge holonomies by a smooth connection.
- The compact Hausdorff projective limit of the graph spaces, its identification with the Gelfand spectrum of the holonomy $C^*$-algebra and density of smooth connections.
- Product Haar marginals under edge addition, reversal and subdivision, including the two-edge map $(h_2,h_1)\mapsto h_2h_1$.
- Existence and uniqueness of the regular probability with these marginals, the Riesz–Markov representation and invariance under gauge transformations and analytic diffeomorphisms.

## Sources

- A. Ashtekar and J. Lewandowski, [*Background independent quantum gravity: a status report*](https://arxiv.org/pdf/gr-qc/0404018v2), arXiv:gr-qc/0404018v2 (2004), §IV.C.1, (4.35)–(4.37), for path conventions; §IV.C.2, (4.42)–(4.44) and the paragraphs surrounding (4.43), for consistency, generalized connections, compactness, smooth holonomies and the regular measure; §IV.C.5, (4.52)–(4.55), for both symmetries.
- J. C. Baez, [*Spin Network States in Gauge Theory*](https://arxiv.org/pdf/gr-qc/9411007v1), arXiv:gr-qc/9411007v1 (1994), §2, the graph measure and the restriction map before Lemma 4, and §4, p. 13, the characterization of the uniform generalized measure by integration on embedded graphs.
