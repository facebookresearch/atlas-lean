# Inverting the ghost coordinates of a Witt vector

Knowing that two Witt vectors with the same ghosts coincide does not say which ghost sequences occur. When $p$ is a unit in the coefficient ring, one can take any sequence of ghost values and recover the Witt coordinates one at a time. The two substitution identities tell the two halves of the story: taking ghosts gives back the prescribed sequence, and decoding gives back the original vector.

## The coordinate polynomials

- [Exactly which variables occur in a Witt polynomial](variables.md)
- [Recovering a coordinate recursively from formal ghosts](inverse-recursion.md)

## The two inverse substitutions

- [The recovered coordinates have the prescribed ghosts](ghosts-of-inverse-coordinates.md)
- [Decoding the ghosts recovers the original coordinate](inverse-of-ghost-coordinates.md)

## The ring of ghost sequences

- [The ghost map is a ring isomorphism when the prime is a unit](ghost-isomorphism.md)

## Related results

- [The rational recursion isolates one output coordinate at a time](https://github.com/facebookresearch/atlas-lean/blob/9960761e31eea47050a024ad92afd9e8ec604c2d/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/universal-witt-coordinate-polynomials/triangular-rational-recursion.md)
- [Universal integral coordinates for a polynomial on ghosts](https://github.com/facebookresearch/atlas-lean/blob/9960761e31eea47050a024ad92afd9e8ec604c2d/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/universal-witt-coordinate-polynomials/universal-integral-family.md)
- [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md)
- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.3, p. 3, for the invertible-prime ghost isomorphism; §4.2, p. 6, equation (4.2.1) and the paragraph before Lemma 4.2.2, for the prime-indexed polynomials and the rational change of coordinates.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [variables and the inverse recursion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L156-L198), [the two inverse substitutions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L252-L279), and [the ring isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Basic.lean#L320-L335).
