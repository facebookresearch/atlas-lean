# Ext vanishing on ideal quotients bounds injective dimension

Let $R$ be a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Let $K$ be an $R$-[module](../../../Algebra/modules/module.md). Let $d$ be a nonnegative integer.
If $\operatorname{Ext}^i_R(R/I, K) = 0$ for every [ideal](../../commutative-rings/ideal.md) $I$ of $R$ and every integer
$i > d$, then $K$ has [injective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
at most $d$.

Here $\operatorname{Ext}^i_R(M,K)=\operatorname{Hom}_{D(R)}(M,K[i])$ for $R$-modules $M$ and $K$ placed in degree $0$ of the
[derived category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D(R)$ of $R$-modules.

## Depends on

- [Injective dimension of an object](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)

## Proof depends on

- [Baer's criterion for injective modules](../../../Algebra/modules/baer-criterion.md)

## Expansion

- Prove that every $R$-module $K$ admits a quasi-isomorphism $K \to I^\bullet$ to a complex of
  injective $R$-modules with $I^i = 0$ for every integer $i < 0$ (The Stacks Project, Derived Categories,
  Lemma 13.15.5, tag 05T6).
- Prove that if $K\to I^\bullet$ is such a quasi-isomorphism and $J=\operatorname{Ker}(I^d\to I^{d+1})$, then with
  $K'=(I^0\to\cdots\to I^{d-1})$ there is a distinguished triangle $J[-d]\to K\to K'\to J[1-d]$ in $D(R)$ (The Stacks Project,
  More on Algebra, proof of Lemma 15.71.2, tag 0A5T).
- Prove that for every ideal $I$ of $R$ this triangle gives an exact sequence
  $\operatorname{Ext}^d_R(R/I,K')\to\operatorname{Ext}^1_R(R/I,J)\to\operatorname{Ext}^{1+d}_R(R/I,K)$ (The Stacks Project, More on Algebra,
  proof of Lemma 15.71.2, tag 0A5T).
- Prove that if $K'$ is a complex of injective $R$-modules concentrated in degrees $0,\ldots,d-1$, then
  $\operatorname{Ext}^i_R(N,K')=0$ for every $R$-module $N$ and every integer $i\notin[0,d-1]$ (The Stacks Project, More on Algebra,
  proof of Lemma 15.71.2, implication (1) ⇒ (2), tag 0A5T).

## Sources

- The Stacks Project, version a04446e (28 July 2026), More on Algebra, Lemma 15.71.2, tag 0A5T, for $K$ a module placed in degree $0$, <https://stacks.math.columbia.edu/tag/0A5T>.
- The Stacks Project, version a04446e (28 July 2026), Derived Categories, Definition 13.27.1, tag 06XP, <https://stacks.math.columbia.edu/tag/06XP>.
