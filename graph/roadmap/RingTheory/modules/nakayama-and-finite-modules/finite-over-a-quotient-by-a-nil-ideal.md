# Lifting module-finiteness across a surjection with finitely generated nil kernel

Let $R$ be a commutative ring with identity, let $S$ and $T$ be commutative unital $R$-algebras, and let $f:S\to T$ be a surjective $R$-algebra homomorphism. Suppose that $T$ is finitely generated as an $R$-module. Write $I=\ker(f)$ and assume both of the following:

- $I$ is finitely generated as an ideal of $S$.
- Every $x\in I$ is nilpotent: for each such $x$ there is an integer $n\ge 1$ with $x^n=0$ in $S$.

Then $S$ is finitely generated as an $R$-module. The generators of the kernel are taken over $S$, whereas the module-finiteness of $T$ and the conclusion for $S$ are both over $R$.

## Related results

- [Finitely generated module](../finitely-generated-module.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Radical of an ideal](../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md), for the nilradical as the radical of the zero ideal.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.finite_of_surjective_of_ker_le_nilradical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/NilpotentKer.lean#L23 "Module.finite_of_surjective_of_ker_le_nilradical").
