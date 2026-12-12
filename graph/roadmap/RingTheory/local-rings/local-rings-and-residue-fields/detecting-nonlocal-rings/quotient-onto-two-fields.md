# A nonlocal commutative ring has a quotient that is a product of two fields

Let $R$ be a commutative ring with identity and $0\ne1$. If $R$ is not local, then there exist fields $K_1,K_2$ and a surjective unital ring homomorphism

$$R\longrightarrow K_1\times K_2.$$

Surjectivity is onto the product: every pair of field elements is the image of one element of $R$. This does not assert that $R$ itself splits as a product, or that the two fields are nonisomorphic.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalRing.exists_surjective_of_not_isLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/NonLocalRing.lean#L82 "IsLocalRing.exists_surjective_of_not_isLocalRing").
