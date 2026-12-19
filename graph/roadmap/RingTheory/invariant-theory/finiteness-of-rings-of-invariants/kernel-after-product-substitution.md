# Four generators of the kernel after product substitution

Let $k$ be a field of characteristic zero. On $k[x,v,t,u]$ let $\Delta'=x^2\partial_v+xv\partial_t+t\partial_u$, using formal partial derivatives. Define

$$
\begin{aligned}
h_1&=x,\\
h_2&=2xt-v^2,\\
h_3&=3x^3u-3xvt+v^3,\\
h_4&=8xt^3+9x^4u^2-18x^2tuv-3t^2v^2+6xuv^3.
\end{aligned}
$$

Then $\ker\Delta'=k[h_1,h_2,h_3,h_4]$.

## Depends on

- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [A relative derivation with values in a semimodule](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)
- [Partial derivatives are the coordinates of a polynomial differential](../../algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/partial-derivative-coordinates.md)

## Proof depends on

- [Projection onto the constants using a slice](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/slice-projection.md), with slice $v/x^2$ in the localization.
- [Local nilpotence of a derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md)
- [Localization at constants of a locally nilpotent derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/localizing-constants.md)
- [A slice gives a polynomial ring over the kernel](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/slice-theorem.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Expansion

Use the slice $v/x^2$ after inverting $x$. Verify $x^2 h_4=h_2^3+h_3^2$. Compute the ideal of relations of the four images modulo $x$ and use it to remove one factor of $x$ from a denominator. In the last line of the argument use the four $h_i$ of Lemma 3.3, not the separating polynomials of Theorem 2.1.

## Sources

- Emilie Dufresne and Martin Kohls, [*A finite separating set for Daigle and Freudenburg’s counterexample to Hilbert’s fourteenth problem*](https://arxiv.org/pdf/0912.0638v1), arXiv:0912.0638v1 (3 December 2009), Lemma 3.3(b), p. 5, including the polynomial expression for $h_4$; equation (4) and the computation of relations modulo $x$, pp. 5–6.
- The [White Rose record](https://eprints.whiterose.ac.uk/id/eprint/138125/) links the [accepted manuscript](https://eprints.whiterose.ac.uk/138125/1/0912.0638v1.pdf), identified as such on its cover (read 19 December 2026). The article begins with the arXiv:0912.0638v1 identifier; printed pages 1–6 follow the cover. Journal edition: [*Communications in Algebra* **38** (2010), no. 11, 3987–3992](https://doi.org/10.1080/00927872.2010.507230) (not read; unverified).
