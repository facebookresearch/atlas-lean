# The invariant regular probability from all finite holonomy products

On an oriented real-analytic three-manifold $\Sigma$, fix a trivialization of the trivial $G=SU(2)$ bundle. Let $\overline{\mathcal A}$ be the space of generalized connections with the topology of pointwise convergence on edges. Paths are finite concatenations of oriented analytic embedded intervals, taken up to orientation-preserving reparametrization and cancellation of retracings. The assignments invert labels on reversal and multiply them with the later segment on the left. They need not be continuous in the path.

Let $\mu_H$ be normalized Haar measure on $G$. For each graph $\gamma$ of finitely many oriented analytic embedded intervals meeting only at common endpoints, order its edges $e_1,\ldots,e_n$ and put

$$
p_\gamma(\bar A)=(\bar A(e_1),\ldots,\bar A(e_n)).
$$

There is a unique regular Borel probability $\mu_{\mathrm{AL}}$ on $\overline{\mathcal A}$, the Ashtekar–Lewandowski measure, such that for every such graph and every continuous $f:G^n\to\mathbb C$,

$$
\int_{\overline{\mathcal A}} f(p_\gamma(\bar A))\,d\mu_{\mathrm{AL}}(\bar A)
=\int_{G^n} f\,d\mu_H^{\otimes n}.
$$

Thus the joint law on each graph is product Haar measure. It is consistent under refinement, including edge subdivision, reversal and addition. The empty product is a point of mass one. Independence concerns the edges of one graph, not a path and its reverse.

The measure is invariant under every gauge $g:\Sigma\to G$, without a regularity restriction, and every analytic diffeomorphism $d$ of $\Sigma$. For an edge $e$ from $s$ to $t$, the actions are

$$
(g\cdot\bar A)(e)=g(t)\bar A(e)g(s)^{-1},\qquad
(d\cdot\bar A)(e)=\bar A(d^{-1}\circ e).
$$

## Depends on

- [Analytic edge refinements and density of smooth holonomies](analytic-edge-refinements-and-density-of-smooth-holonomies.md): the space of assignments, graph projections and refinement maps.
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Existence of Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md): normalize on the entire compact group.
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Regular measure](../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Measure of a box in a finite product](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/measure-pi-pi.md)
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Finite measures on a pseudometrizable space are weakly regular](../../../MeasureTheory/measures/regular-measures/finite-measures-on-pseudometrizable-spaces-are-weakly-regular.md): on a finite graph space the closed sets are compact.
- [Uniqueness of regular left-invariant measures up to a scalar](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md): only for the finite graph spaces.
- [Reindexing a finite product measure](../../../MeasureTheory/integration/finite-products-of-measures/reindexing-a-finite-product-measure.md)
- [Multiplicative shear preserves a product measure](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/multiplicative-shear-preserves-product-measure.md)
- [Second projection of a product measure](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/second-projection-of-a-product-measure.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md): compare the finite graph laws on rectangles.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Finite regular representing measure of a positive continuous functional](../../../MeasureTheory/integration/compact-riesz-representations/continuous-riesz-measure.md)
- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md)

## Expansion

- Consistency of the finite laws under ordered multiplication of subedge labels and inversion.
- Extension of integration on continuous cylinders to a positive functional, regular representation and invariance under both actions.

## Sources

- A. Ashtekar and J. Lewandowski, [*Background independent quantum gravity: a status report*](https://arxiv.org/pdf/gr-qc/0404018v2), arXiv:gr-qc/0404018v2 (2004), §IV.C.2, (4.42)–(4.44) and the paragraphs surrounding (4.43), for the setting of the consistent graph measures (not read; unverified); §IV.C.5, (4.52)–(4.55), for the two actions (not read; unverified).
- J. C. Baez, [*Spin Network States in Gauge Theory*](https://arxiv.org/pdf/gr-qc/9411007v1), arXiv:gr-qc/9411007v1 (1994), §2, the graph measure and restriction map before Lemma 4 (not read; unverified); §4, p. 13, for the characterization by integration on embedded graphs (not read; unverified).
- The main result is derived here.
