# Monic polynomials in the root-adjunction colimit lift to one stage

Let $A$ be a commutative ring with identity. Set $R_0=A$ and $R_{n+1}=F(R_n)$ for each nonnegative integer $n$, with transition map the structure map $R_n\to F(R_n)$. Let $B$ be the colimit of this chain, with compatible ring maps $\iota_n:R_n\to B$. Here the colimit means that every compatible family of identity-preserving ring maps from the stages to a common commutative ring with identity factors uniquely through $B$. For every positive-degree monic polynomial $p\in B[T]$, there are a nonnegative integer $N$ and a monic polynomial $q\in R_N[T]$ of the same degree such that applying $\iota_N$ to the coefficients of $q$ gives $p$. A polynomial of positive degree is monic when its leading coefficient is the identity of its coefficient ring.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The simultaneous root-adjunction algebra](simultaneous-root-adjunction.md)

## Proof depends on

- [The ring of stage representatives in a filtered colimit](../../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/ring-of-stage-representatives.md)

## Sources

- The Stacks Project Authors, The Stacks Project, More on Algebra, §15.14, “Absolute integral closure,” Lemma 15.14.6, proof, common stage for the coefficients of a monic polynomial (Tag 0DCR, https://stacks.math.columbia.edu/tag/0DCR).
