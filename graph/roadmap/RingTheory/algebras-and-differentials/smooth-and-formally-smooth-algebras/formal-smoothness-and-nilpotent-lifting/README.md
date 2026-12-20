# Formal smoothness and lifting through nilpotent ideals

Let $A$ be a commutative unital algebra over a commutative ring $R$ with identity. Then $A$ is formally smooth over $R$ if and only if the following test holds. For every commutative unital $R$-algebra $B$ and every ideal $I$ of $B$ satisfying $I^2=0$, reduction induces a surjection

$$\operatorname{Hom}_{R\text{-alg}}(A,B)\longrightarrow\operatorname{Hom}_{R\text{-alg}}(A,B/I),\qquad h\longmapsto q\circ h,$$

where $q:B\to B/I$ is the quotient map. Thus at least one lift is required for each map to $B/I$, not a unique lift. It suffices to take the test algebras in the larger of the universes of $R$ and $A$.

## Idea

A homomorphism into a quotient is the downstairs datum. A lift must agree with it after reduction. In a square-zero ideal, products of two corrections vanish; this is why that case is the basic lifting test.

Related reading: [Smooth algebra](../../kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/smooth-algebra.md), [Formally smooth lifts of the same algebra modulo a fixed nilpotent base ideal are isomorphic](../exists-alg-equiv-comp-eq-of-is-nilpotent.md).

## Statements

- [Formal smoothness is equivalent to the square-zero lifting test](square-zero-lifting-test.md)
- [Lifting an algebra map through a nilpotent ideal](lifting-modulo-a-nilpotent-ideal.md)
- [Polynomial algebras in arbitrarily many variables are formally smooth](polynomial-algebras.md)
- [Formal smoothness is preserved by composition](composition.md)
- [Testing formal smoothness by a section modulo the square of a presentation kernel](section-modulo-the-square-of-the-kernel.md)
- [A surjective ring map is formally smooth exactly when its kernel is idempotent](quotient-kernel-test.md)
