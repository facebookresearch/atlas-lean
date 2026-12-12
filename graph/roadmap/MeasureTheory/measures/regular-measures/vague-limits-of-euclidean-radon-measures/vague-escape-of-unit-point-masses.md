# Vague escape of unit point masses

On $\mathbb R$ let $\delta_j$ put unit mass at the positive integer $j$ and no mass elsewhere. Then $\delta_j$ converges vaguely to the zero measure: for every real continuous function $f$ of compact support,

$$
\lim_{j\to\infty}\int_{\mathbb R} f\,d\delta_j=0.
$$

This convergence to zero does not hold for the class of all bounded continuous tests.

## Depends on

- [Vague convergence on compactly supported tests](vague-convergence-on-compactly-supported-tests.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Integral against a scalar point-mass measure](../../../signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): integration against a unit point mass evaluates the test at its location (the real scalar case).
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): a compact support on the real line is bounded, so the positive integers eventually lie outside it.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§5.3, Example 5.13(2), p. 132](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=135), which gives the example with the proof as an exercise. Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS, [Appendix A.8, example following Lemma A.36, p. 330](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=342), gives the translated unit point masses as the counterexample for bounded continuous tests; [equation (A.67), p. 328](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=340) specifies vague convergence.
