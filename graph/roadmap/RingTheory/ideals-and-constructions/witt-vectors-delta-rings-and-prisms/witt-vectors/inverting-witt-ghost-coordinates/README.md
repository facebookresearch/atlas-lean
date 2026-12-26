# Inverting the ghost coordinates of a Witt vector

Let $p$ be prime and let $R$ be a commutative ring with identity in which $p$ is invertible. The ghost map $x\mapsto(w_0(x),w_1(x),\ldots)$, with $w_n(x)=\sum_{i=0}^n p^i x_i^{p^{n-i}}$, is a ring isomorphism from the $p$-typical Witt ring $W_p(R)$ onto $R^{\mathbb N}$ with pointwise addition and multiplication.

## Idea

Knowing that two Witt vectors with the same ghosts coincide does not say which ghost sequences occur. When $p$ is a unit in the coefficient ring, one can take any sequence of ghost values and recover the Witt coordinates one at a time, by a recursion that divides by powers of $p$. The two substitution identities tell the two halves of the story: taking ghosts gives back the prescribed sequence, and decoding gives back the original vector. The recursion and both substitutions hold with $p$ replaced by any natural number $d$ that is a unit in $R$; the formula for the variables instead assumes $d\ne0$ and characteristic zero in $R$.

## Statements

- [The ghost map is a ring isomorphism when the prime is a unit](ghost-isomorphism.md): the main statement.
- [Exactly which variables occur in a Witt polynomial](variables.md)
- [Recovering a coordinate recursively from formal ghosts](inverse-recursion.md)
- [The recovered coordinates have the prescribed ghosts](ghosts-of-inverse-coordinates.md)
- [Decoding the ghosts recovers the original coordinate](inverse-of-ghost-coordinates.md)

## Related results

- [Ghost components determine Witt vector coefficients](../coeff-eq-coeff-of-forall-ghost-component.md)
- [Ghost data compatible with a Frobenius lift come from a Witt vector](../exists-forall-ghost-component-eq-of-sub.md)

## Sources

- Johan Commelin and Robert Y. Lewis, [*Formalizing the Ring of Witt Vectors*](https://arxiv.org/pdf/2010.02595v2), arXiv:2010.02595v2, §2.3, p. 3, for the invertible-prime ghost isomorphism; §4.2, p. 6, equation (4.2.1) and the paragraph before Lemma 4.2.2, for the prime-indexed polynomials and the rational change of coordinates.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [variables and the inverse recursion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L156-L198), [the two inverse substitutions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/WittPolynomial.lean#L252-L279), and [the ring isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/WittVector/Basic.lean#L320-L335).
