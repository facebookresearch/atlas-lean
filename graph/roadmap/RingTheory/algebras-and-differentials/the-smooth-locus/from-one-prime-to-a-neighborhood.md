# A smooth prime has a smooth principal neighborhood

Let $R\to A$ be a finitely presented map of commutative rings with identity. Suppose $\mathfrak p$ is a prime ideal of $A$ for which $A_{\mathfrak p}$ is formally smooth over $R$. There exists an element $f\in A\setminus\mathfrak p$ such that $A[1/f]$ is smooth over $R$. Thus the algebra in the conclusion is obtained by inverting one element outside $\mathfrak p$, rather than all elements outside $\mathfrak p$.

## Related results

- [Smoothness at a prime from smoothness of a basic open](../smooth-and-formally-smooth-algebras/is-smooth-at-of-formally-smooth-localiza.md)

## Sources

- The Stacks Project, [Definition 10.137.10 (Tag 00TB)](https://stacks.math.columbia.edu/tag/00TB), statement revision `497ce80ea5ec655aaca1cb98f9324e26c3c10dc7`, for the definition in terms of one smooth principal neighborhood. Its definition does not itself prove the implication from formal smoothness of the local ring; the pinned theorem proves that implication for finitely presented algebras.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.IsSmoothAt.exists_notMem_smooth](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L149 "Algebra.IsSmoothAt.exists_notMem_smooth").
