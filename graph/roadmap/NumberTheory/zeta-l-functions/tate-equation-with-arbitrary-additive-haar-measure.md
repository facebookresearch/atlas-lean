# Tate's local functional equation

This node is still to be broken down. It covers the local zeta integrals of Tate's thesis and their functional
equation, which define Tate's local factors. Let $F$ be a local field, $\psi$ a nontrivial unitary additive character, $dx$ a
[Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md) on $F$ and $d^\times x$ a Haar measure on $F^\times$, $\hat f$ the Fourier transform of a
Schwartz–Bruhat function $f$ with respect to $\psi$ and $dx$, and $\chi$ a quasi-character of $F^\times$, not necessarily unitary.

- **Local zeta integrals.** $Z(f, \chi, s) = \int_{F^\times} f(x) \chi(x) \lvert x \rvert^s \, d^\times x$ converges for
  $\operatorname{Re} s$ large and continues meromorphically.
- **Local functional equation.** There is a meromorphic function $\gamma(\chi, \psi, s)$, independent of $f$ and of $d^\times x$ but
  depending on $dx$ (so written $\gamma(\chi, \psi, dx, s)$ when the measure varies), with
  $Z(\hat f, \chi^{-1}, 1 - s) = \gamma(\chi, \psi, s)\, Z(f, \chi, s)$ for all $f$; it is written
  $\gamma = \varepsilon(\chi, \psi, s) L(\chi^{-1}, 1 - s) / L(\chi, s)$ with Tate's local $L$- and $\varepsilon$-factors.

Here $F$ is nondiscrete and locally compact, $|\cdot|$ is its Haar modulus, the characters are continuous, and the Fourier kernel is $\psi(xy)$. The equation is an identity of meromorphic functions of $s\in\mathbb C$. With the dependence on $dx$ explicit, the normalized multiplier $\varepsilon(\chi,\psi,dx,s)$ is entire and nowhere zero, independent of $d^\times x$, and of the form $A e^{Bs}$ for constants $A\in\mathbb C^\times$ and $B\in\mathbb C$.

## Depends on

- [Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md), for the choice of measures
- [Modulus of a locally compact field](tate-local/modulus.md), for the normalized absolute value
- [Schwartz functions and their seminorm topology](../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md), for the archimedean test functions
- [Schwartz--Bruhat test function](tate-local/is-schwartz-bruhat.md), for the nonarchimedean test functions only
- [Local zeta integral](tate-local/local-zeta.md), for the integral in its convergence region, up to multiplicative measure scale
- [Local Fourier transform](tate-local/tate-fourier.md), for the kernel $\psi(xy)$
- [Normalization of Tate's local $L$- and $\varepsilon$-factors](normalization-of-tate-local-factors.md), for the local factors and the normalized equation
- [Meromorphic function on a region](../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Entire functions](../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md), for the normalized multiplier

## Proof depends on

- [Convergence and continuation of Tate's local zeta integrals](convergence-and-continuation-of-tate-local-zeta-integrals.md), for convergence, continuation and the nonvanishing test function
- [Fubini's theorem for iterated integrals](../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the comparison of two test functions in Lemma 4.22
- [Uniqueness of regular left-invariant measures up to a scalar](../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for changing the scale of the multiplicative Haar measure
- [Dominated convergence theorem along a countably generated filter](../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for removing the ratio cutoff from the products of convergent integrals

## Expansion

Work out the test functions and factors of Lemma 4.20 with its stated measures: the real Gaussian and its odd variant, the complex Gaussian times a monomial, the unramified indicator and the ramified calculation using the Gauss sums of Proposition 4.21. Track changes of $\psi$ and $dx$. Use the comparison on the common strip to pass from a single test function to every $f$.

In Lemma 4.22 restrict the ratio $t=y/x$ of the two integration variables to $R^{-1}\le |t|_F\le R$ for $R>1$ before expanding the Fourier transform and applying Fubini. Remove the cutoff in the original products, not in an untruncated triple integral.

## Related results

- [Local functional equation of Tate's thesis](../../RepresentationTheory/automorphic-representations/abelian-langlands-and-tate-thesis/local-functional-equation-tate-thesis.md), for the special case of finite-place completions of number fields with self-dual additive measure.

## Sources

- B. Poonen, [*Tate's thesis*](https://math.mit.edu/~poonen/786/notes.pdf), MIT 18.786, Spring 2015, PDF of 2025-10-11, §§4.1–4.5, pp. 13–16, Definition 4.17 and §§4.7–4.9, p. 19, Theorem 4.18, especially (e), (5) and the paragraph following it, pp. 19–20; Lemma 4.20, Proposition 4.21, Lemma 4.22 and the conclusion of the proof, pp. 21–25.
