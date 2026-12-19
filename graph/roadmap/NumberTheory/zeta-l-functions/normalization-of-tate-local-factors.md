# Normalization of Tate's local $L$- and $\varepsilon$-factors

Let $F$ be a nondiscrete locally compact field. Use the Haar modulus $|\cdot|_F$, the square of the usual absolute value for $F=\mathbb C$. For a continuous character $\chi:F^\times\to\mathbb C^\times$ and $s\in\mathbb C$, put $\lambda=\chi|\cdot|_F^s$ and $L(\chi,s)=L(\lambda)$. With $w\in\mathbb C$ and $\Gamma$ Euler's gamma function, use the following conventions for meromorphic factors:

- For nonarchimedean $F$ with valuation ring $\mathcal O$ and uniformizer $\varpi$, use $L(\lambda)=(1-\lambda(\varpi))^{-1}$ if $\lambda$ is trivial on $\mathcal O^\times$, and $L(\lambda)=1$ otherwise.
- For $F=\mathbb R$ and $\lambda(x)=x^{-a}|x|^w$ with $a\in\{0,1\}$, use $L(\lambda)=\pi^{-w/2}\Gamma(w/2)$.
- For $F=\mathbb C$ and $\lambda(z)=z^{-a}\bar z^{-b}|z|_F^w$ with integers $a,b$ satisfying $\min(a,b)=0$, use $L(\lambda)=2(2\pi)^{-w}\Gamma(w)$.

Fix a nontrivial continuous unitary additive character $\psi$ and Haar measures $dx$ on $F$ and $d^\times x$ on $F^\times$. For Schwartz–Bruhat $f$ (Schwartz on $\mathbb R$ or $\mathbb C$ and locally constant of compact support otherwise), use $\hat f(y)=\int_F f(x)\psi(xy)\,dx$ and $Z(f,\chi,s)=\int_{F^\times}f(x)\lambda(x)\,d^\times x$ in its region of convergence. The local $\varepsilon$-factor denotes the multiplier in the normalized equation

$$
\frac{Z(\hat f,\chi^{-1},1-s)}{L(\chi^{-1},1-s)}
=\varepsilon(\chi,\psi,dx,s)\frac{Z(f,\chi,s)}{L(\chi,s)}
$$

for all such $f$, with quotients interpreted by holomorphic continuation.

## Depends on

- [Modulus of a locally compact field](../not-yet-classified/tate-local/modulus.md), for the normalized absolute value
- [Uniformizers for a discrete valuation](../../RingTheory/valuation-rings/discrete-valuation-rings/uniformizer.md)
- [Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md), for the choice of measures
- [Schwartz functions and their seminorm topology](../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md), for the archimedean test functions
- [Schwartz--Bruhat test function](../not-yet-classified/tate-local/is-schwartz-bruhat.md), for the nonarchimedean test functions only
- [Local Fourier transform](../not-yet-classified/tate-local/tate-fourier.md), for the kernel $\psi(xy)$
- [Local zeta integral](../not-yet-classified/tate-local/local-zeta.md), for the integral in its convergence region, up to multiplicative measure scale
- [Holomorphic function](../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Meromorphic function on a region](../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Weierstrass product for the reciprocal gamma function](../../Analysis/special-functions/gamma-function/euler-gamma-function/weierstrass-product-for-the-reciprocal-gamma-function.md), for the convention defining $\Gamma$ by continuation of Euler’s integral

## Proof depends on

- [The ring defined by a discrete valuation](../../RingTheory/valuation-rings/discrete-valuation-rings/ring-of-a-discrete-valuation.md), for checking that the ratio of two uniformizers is a unit when verifying well-definedness

## Expansion

Separate the character coordinates of Corollary 4.15 from the definitions of the factors. Account for the choice of uniformizer and the use of the twisted dual $\lambda^{-1}|\cdot|_F$ in the normalized equation.

## Sources

- B. Poonen, [*Tate's thesis*](https://math.mit.edu/~poonen/786/notes.pdf), MIT 18.786, Spring 2015, PDF of 2025-10-11, §§4.1–4.2, p. 13; Definitions 4.6–4.7, pp. 15–16; §4.6, pp. 17–19, especially Corollary 4.15 and Definition 4.17; §§4.7–4.9 and (5) in Theorem 4.18(e), pp. 19–20.
