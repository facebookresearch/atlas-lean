# A finite-dimensional algebra over a field is Artinian

Let $k$ be a field and $R$ a commutative ring with identity together with a ring homomorphism $k \to R$, making $R$ a $k$-algebra and in particular a vector space over $k$. If $R$ is finite-dimensional as a vector space over $k$, then $R$ is Artinian.

## Remarks

- Altman–Kleiman state the same setting as Exercise (16.28), p. 100, and conclude that $R$ is also Noetherian; that every Artinian ring is Noetherian is part of the [Akizuki–Hopkins theorem](akizuki-hopkins-theorem.md).
- Mathlib also allows noncommutative rings: let $A$ be a left Artinian ring and $B$ a ring that is finitely generated as a left $A$-module. If $(a\cdot b)c=a\cdot(bc)$ for all $a\in A$ and $b,c\in B$, then $B$ is left Artinian. See [the scalar-tower theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Module.lean#L392 "IsArtinianRing.of_finite").

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Artinian ring](artinian-ring.md)

## Sources

- The Stacks Project, version 58aa526 (10 December 2026), Lemma 10.53.2, <https://stacks.math.columbia.edu/tag/00J6>.
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, version of September 1, 2013, Worldwide Center of Mathematics, open copy under the CC BY-NC-SA 3.0 license at <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (16.28), p. 100, with its solution on p. 219.
