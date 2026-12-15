# Ext groups of modules

Let $R$ be a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $M$ and $N$ be [$R$-modules](../../../../Algebra/modules/module.md). Fix a free resolution
$F_\bullet$ of $M$. For every integer $i \geq 0$, define
$\operatorname{Ext}^i_R(M,N)$ to be the $i$th cohomology group of the
cohomological complex

$$
\operatorname{Hom}_R(F_\bullet,N):
\operatorname{Hom}_R(F_0,N)\longrightarrow
\operatorname{Hom}_R(F_1,N)\longrightarrow
\operatorname{Hom}_R(F_2,N)\longrightarrow\cdots.
$$

For every integer $i < 0$, set $\operatorname{Ext}^i_R(M,N)=0$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)

## Expansion

- Define free resolutions of an $R$-module and the complex $\operatorname{Hom}_R(F_\bullet, N)$ (Stacks Section 10.71).
- Define cochain complexes of $R$-modules and their cohomology groups (used without definition in Stacks Section 10.71).
- Prove that every $R$-module has a free resolution (Stacks Lemma 10.71.1).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.71 (Ext groups), definition of $\operatorname{Ext}^i_R(M,N)$.
