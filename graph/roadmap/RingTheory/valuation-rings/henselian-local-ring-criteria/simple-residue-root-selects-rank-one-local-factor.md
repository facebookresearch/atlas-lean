# A simple residue root selects a rank-one local factor

**Lemma (Stacks Project, Lemma 10.153.3, proof of (10) to (1)).** Let $R$ be a commutative local ring with maximal ideal $\mathfrak m$ and residue field $k=R/\mathfrak m$. Let $f\in R[T]$ be monic, write $\bar f$ for its coefficientwise reduction, and suppose $a_0\in k$ is a simple root of $\bar f$, meaning $\bar f(a_0)=0$ and $\bar f'(a_0)\ne 0$. Suppose $S=R[T]/(f)$ is a finite product of local rings $A_1,\ldots,A_r$, each given the $R$-algebra structure induced by projection. Then some $A_j$ is free of rank one over $R$. There is a $k$-algebra isomorphism $A_j/\mathfrak m A_j\cong k$ under which the projection from $S/\mathfrak m S\cong k[T]/(\bar f)$ is evaluation at $a_0$.

## Proof

Since $f$ is monic, polynomial division gives a unique representative of degree less than $\deg f$ for each class in $S$, so $S$ is finite free over $R$. Each $A_i$ is a direct summand of $S$ and therefore is finite free by Kaplansky's theorem. As $A_i$ is nonzero, $A_i/\mathfrak m A_i$ is nonzero; it is local because it is a proper quotient of a local ring.

Write $\bar f=(T-a_0)h$ with $h(a_0)\ne 0$. The two factors are coprime, so the Chinese remainder theorem splits $k[T]/(\bar f)$ into the factor $k[T]/(T-a_0)\cong k$ and the factor $k[T]/(h)$. In the decomposition $S/\mathfrak m S\cong\prod_i A_i/\mathfrak m A_i$, the idempotent that is $1$ on the field factor and $0$ on the other factor has coordinates in $\{0,1\}$, since each quotient is local. Exactly one coordinate is $1$: otherwise the field factor would be zero or a product of two or more nonzero rings. Thus the projection onto that coordinate is evaluation at $a_0$ after identifying its quotient with $k$. Since reducing a free basis gives a basis over $k$, the one-dimensional quotient forces $A_j$ to have rank one over $R$.

## Depends on

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Kaplansky's theorem on projective modules over local rings](../../modules/kaplansky-projective-local-free.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.3, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG), proof of (10) to (1), from reduction modulo $\mathfrak m$ through the rank-one conclusion; opening factorization in the proof of (3) to (1).
