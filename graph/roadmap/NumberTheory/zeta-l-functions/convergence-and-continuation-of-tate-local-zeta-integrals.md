# Convergence and continuation of Tate's local zeta integrals

Let $F$ be a nondiscrete locally compact field with Haar modulus $|\cdot|_F$. Let $\chi:F^\times\to\mathbb C^\times$ be a continuous character, with real exponent $\sigma$ given by $|\chi(x)|=|x|_F^\sigma$. Choose any Haar measure $d^\times x$ on $F^\times$. Take $f:F\to\mathbb C$ Schwartz for $F=\mathbb R$ or $\mathbb C$ and locally constant of compact support otherwise.

For $s\in\mathbb C$ with $\operatorname{Re}s>-\sigma$, the integral

$$
Z(f,\chi,s)=\int_{F^\times}f(x)\chi(x)|x|_F^s\,d^\times x
$$

converges absolutely and is holomorphic in $s$. It extends meromorphically to $\mathbb C$, and its quotient by Tate's factor $L(\chi,s)$ extends holomorphically to all of $\mathbb C$. For each fixed $\chi$ there exists such an $f$, independent of $s$, for which the continued quotient is nowhere zero on $\mathbb C$.

## Depends on

- [Modulus of a locally compact field](../not-yet-classified/tate-local/modulus.md), for the normalized absolute value
- [Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md), for the choice of measures
- [Schwartz functions and their seminorm topology](../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md), for the archimedean test functions
- [Schwartz--Bruhat test function](../not-yet-classified/tate-local/is-schwartz-bruhat.md), for the nonarchimedean test functions only
- [Local zeta integral](../not-yet-classified/tate-local/local-zeta.md), for the integral in its convergence region, up to multiplicative measure scale
- [Normalization of Tate's local $L$- and $\varepsilon$-factors](normalization-of-tate-local-factors.md), for $L(\chi,s)$
- [Holomorphic function](../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Meromorphic function on a region](../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)

## Proof depends on

- [Tail of a geometric series](../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md), for summing the bounds on annuli near zero
- [Local Fourier transform](../not-yet-classified/tate-local/tate-fourier.md), for the kernel $\psi(xy)$
- [Unramified local Tate zeta computation](../../RepresentationTheory/automorphic-representations/abelian-langlands-and-tate-thesis/unramified-local-tate-zeta-computation.md), for the unramified calculation with conductor-zero additive character and self-dual measure
- [Fubini's theorem for iterated integrals](../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the comparison of two test functions in Lemma 4.22

## Expansion

Bound the integral at infinity and on shrinking annuli at zero, and justify differentiation on the convergence half-plane. For continuation, supply a test function on each character component as in Lemma 4.20, prove the two-function identity of Lemma 4.22 on the common strip and glue the normalized quotients as on p. 25.

## Sources

- B. Poonen, [*Tate's thesis*](https://math.mit.edu/~poonen/786/notes.pdf), MIT 18.786, Spring 2015, PDF of 2025-10-11, Definition 4.6, p. 15, Corollaries 4.11 and 4.13, p. 18, Theorem 4.18(a)–(d) and the convergence and holomorphy arguments, pp. 19–20, Lemmas 4.20 and 4.22 and the conclusion of the proof, pp. 21–25.
