# Fourier inversion for absolutely summable coefficients on a compact abelian group

Let $G$ be a compact Hausdorff abelian group with Haar probability measure $dg$.
For a continuous function $h:G\to\mathbb C$ and a continuous unitary character
$\chi\in\widehat G$, put

$$
c_\chi=\int_G h(g)\overline{\chi(g)}\,dg.
$$

If $\sum_{\chi\in\widehat G}|c_\chi|<\infty$, then

$$
h(g)=\sum_{\chi\in\widehat G}c_\chi\chi(g)\qquad(g\in G),
$$

with absolute and uniform convergence. The sums are over finite subsets ordered by
inclusion. This applies in particular to every finite power of the compact additive
quotient $\mathbb A_K/K$ for a number field $K$, including the trivial group in power zero.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md), normalized to total mass one.
- [The Fourier integral at an inverse character](../../../../Analysis/harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md), for the coefficient convention.

## Proof depends on

- [Pontryagin duality](../../../../Analysis/harmonic-analysis/pontryagin-duality-and-self-duality-of-local-fields.md), for separation of points by characters.
- [Stone–Weierstrass for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), for density of the span of the characters.
- [Finiteness on compact sets](principal-adeles-on-compacts.md), for closedness of $K$ in the adelic application.
- [Compactness of the quotient](compact-adele-quotient.md), for the groups in that application.

## Sources

- B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, §5.4, p. 28 (not read; unverified).
