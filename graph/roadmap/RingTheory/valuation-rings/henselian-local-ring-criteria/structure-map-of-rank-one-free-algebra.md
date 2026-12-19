# The structure map of a rank-one free algebra is an isomorphism

**Lemma (Stacks Project, Lemma 10.153.3, proof of (10) to (1)).** Let $R$ be a commutative local ring and let $A$ be a commutative $R$-algebra that is free of rank one as an $R$-module. Then the structure map $R\to A$ is an isomorphism.

## Proof

Choose a basis element $e$ of $A$ over $R$. Write $1_A=ce$ and $e^2=de$ for $c,d\in R$. The identity $e=1_Ae=cd\,e$ gives $cd=1$ by comparing coefficients in the basis $e$. Thus $c$ is a unit and $1_A$ is itself a basis element. The structure map sends $r$ to $r1_A$, so it is bijective and hence an isomorphism of $R$-algebras.

## Depends on

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.153.3, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG), proof of (10) to (1), the passage from rank one over $R$ to the structure map being an isomorphism.
