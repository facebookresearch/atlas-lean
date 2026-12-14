# Ext vanishing on ideal quotients bounds injective dimension

Let $R$ be a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Let $K$ be an $R$-[module](../../../Algebra/modules/module.md). Let $d$ be a nonnegative integer.
If $\operatorname{Ext}^i_R(R/I, K) = 0$ for every [ideal](../../commutative-rings/ideal.md) $I$ of $R$ and every integer
$i > d$, then $K$ has [injective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
at most $d$.

## Depends on

- [Injective dimension of an object](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [Baer's criterion for injective modules](../../../Algebra/modules/baer-criterion.md)

## Expansion

- Define the Ext groups $\operatorname{Ext}^i_R(M, N)$ of $R$-modules.
- Prove that every $R$-module $K$ admits a quasi-isomorphism $K \to I^\bullet$ to a complex of
  injective $R$-modules with $I^i = 0$ for every integer $i < 0$ (Derived Categories, Lemma 13.15.5,
  tag 05T6, for $K$ placed in degree $0$).

## Sources

- The Stacks Project, version a04446e (28 July 2026), More on Algebra, Lemma 15.71.2, tag 0A5T, for $K$ a module placed in degree $0$, <https://stacks.math.columbia.edu/tag/0A5T>.
