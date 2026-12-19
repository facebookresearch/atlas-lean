# Multiplication for an unramified algebra is localization at an idempotent

Let $R\to S$ be an unramified map of commutative rings with identity, meaning that $S$ is of finite type over $R$ and $\Omega_{S/R}=0$. Put $T=S\otimes_R S$. There exists $e\in T$ with $e^2=e$ and a ring isomorphism $T_e\to S$ whose composite with the localization map $T\to T_e$ sends $x\otimes y$ to $xy$ for $x,y\in S$. Here $T_e$ inverts the powers of $e$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finitely generated algebra](../finitely-generated-algebra.md)
- [Module of Kähler differentials](../differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)
- [Tensor square as a commutative ring](../../modules/descent-coface-maps/r.md)
- [The multiplication homomorphism from a tensor square](weakly-etale-ring-maps/multiplying-the-tensor-factors.md)
- [Idempotent element for a multiplication](../../ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)

## Proof depends on

- [Idempotent generators of finitely generated ideals](../../commutative-rings/pure-ideals-and-finitely-generated-idempotent-id/idempotent-generator.md)
- [The complement of an idempotent](../../ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/complement-of-idempotent.md)

## Expansion

Identify the conormal module of the multiplication kernel with the differentials. Generate the kernel by differences from finitely many algebra generators and pass from its idempotent generator to the localization at the complementary idempotent.

## Sources

- The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (9 December 2026), *Algebra*, [Tag 00UT](https://stacks.math.columbia.edu/tag/00UT), [pinned text](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41385-L41391), for unramifiedness.
- The Stacks Project Authors, *The Stacks Project*, revision `58aa52616ac4dd2abbe09658e4f090f126371076` (9 December 2026), *Algebra*, [Tag 02FL](https://stacks.math.columbia.edu/tag/02FL), [pinned text](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L41550-L41565), for the localization and its proof.
