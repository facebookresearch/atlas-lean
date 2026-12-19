# The four-variable kernel on the hyperplane where the first coordinate vanishes

Over a field $k$ of characteristic zero, consider the $k$-derivation $\Delta=s\partial_t+t\partial_u$ of $k[s,t,u,v]$, with $\partial_z$ the formal partial derivative in $z$. Its kernel is the following subalgebra:

$$\ker\Delta=k[s,2us-t^2,v].$$

## Depends on

- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [A relative derivation with values in a semimodule](../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md)
- [Partial derivatives are the coordinates of a polynomial differential](../../algebras-and-differentials/kahler-differentials-and-derivations/k-hler-differentials/partial-derivative-coordinates.md)

## Proof depends on

- [Projection onto the constants using a slice](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/slice-projection.md), with slice $t/s$ in the localization.
- [Local nilpotence of a derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md)
- [Localization at constants of a locally nilpotent derivation](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/localizing-constants.md)
- [A slice gives a polynomial ring over the kernel](../../algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/slice-theorem.md)

## Expansion

Compute the kernel after inverting $s$ using $t/s$ as a slice. To remove the denominators, control the relations between $2us-t^2$ and $v$ modulo $s$ and cancel powers of $s$ one at a time.

## Sources

- Emilie Dufresne and Martin Kohls, [*A finite separating set for Daigle and Freudenburg’s counterexample to Hilbert’s fourteenth problem*](https://arxiv.org/pdf/0912.0638v1), arXiv:0912.0638v1 (3 December 2009), Proof of Theorem 2.1, equation (2), p. 3. This is the kernel on the four-variable polynomial ring, not an assertion of surjectivity from the five-variable kernel.
- The [White Rose record](https://eprints.whiterose.ac.uk/id/eprint/138125/) links the [accepted manuscript](https://eprints.whiterose.ac.uk/138125/1/0912.0638v1.pdf), identified as such on its cover (read 19 December 2026). The article begins with the arXiv:0912.0638v1 identifier; printed pages 1–6 follow the cover. Journal edition: [*Communications in Algebra* **38** (2010), no. 11, 3987–3992](https://doi.org/10.1080/00927872.2010.507230) (not read; unverified).
