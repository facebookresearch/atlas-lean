# Ext groups of modules

Let $R$ be a [ring](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $M$ and $N$ be [$R$-modules](../../../../Algebra/modules/module.md). Fix a free resolution
$F_\bullet$ of $M$, that is, an exact sequence $\cdots\to F_2\to F_1\to F_0\to M\to0$ of $R$-module maps in which every $F_j$ is a [free](../../../../LinearAlgebra/bases-and-dimension/free-module.md) $R$-module. For every integer $i \geq 0$, define
$\operatorname{Ext}^i_R(M,N)$ to be the $i$th cohomology group, the kernel of the outgoing map at $\operatorname{Hom}_R(F_i,N)$ modulo the image of the incoming one, of the
[cohomological complex](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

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
- [Cochain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

None.

## Expansion

- Prove that every $R$-module has a free resolution (stated without proof in The Stacks project authors, 2026, Tag 00LO, Lemma 10.71.1).

## Sources

- The Stacks Project, read 16 December 2026, Tag 00LO (Section 10.71, Ext groups), definition of $\operatorname{Ext}^i_R(M,N)$.
