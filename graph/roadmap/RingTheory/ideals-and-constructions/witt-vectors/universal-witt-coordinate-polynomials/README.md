# From ghost components to integral Witt coordinate polynomials

To add two $p$-typical Witt vectors, one can prescribe the sum of their ghosts at each level. The problem is to find formulas for the output *coordinates*. More generally, start with a polynomial $\Phi$ in the input labels and require the $n$th output ghost to equal $\Phi$ of the $n$th input ghosts. Over $\mathbb Q$ one solves for the coordinates in order. The key fact is that if $\Phi$ has integer coefficients, so do all the answers. The resulting polynomials can be evaluated even in characteristic $p$, where the rational recursion itself cannot be used.

## Solving the equations over the rationals

- [Rational ghost polynomials determine a unique coordinate family](rational-coordinate-family.md)
- [The rational recursion isolates one output coordinate at a time](triangular-rational-recursion.md)

## Why the formulas work over other rings

- [Integral inputs give integral coefficients in the rational construction](integral-comparison.md)
- [Universal integral coordinates for a polynomial on ghosts](universal-integral-family.md)
- [The ghost identity after changing the coefficient ring](ghost-identity-over-a-ring.md)

## Input labels and coordinate bounds

- [Renaming the inputs commutes with integral coordinate construction](renaming-the-inputs.md)
- [The first input coordinates suffice to compute a given output coordinate](input-coordinates-needed.md)

## Related results

- [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md)
- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)
- [The coordinates of a finite Witt vector](https://github.com/facebookresearch/atlas-lean/blob/a93f8de7f94e52fe9a49f766fe279af1357fe342/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/finite-truncations-of-p-typical-witt-vectors/coordinates-at-finite-length.md)

## Sources

- J. Commelin and R. Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2 (23 December 2020), §4.2, equation (4.2.1), Lemma 4.2.2 and Theorem 4.2.3 on p. 6, and §5.1 on p. 8 for the specializations to addition and multiplication.
