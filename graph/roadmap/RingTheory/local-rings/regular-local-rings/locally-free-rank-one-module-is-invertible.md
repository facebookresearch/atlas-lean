# A finitely presented module that is locally free of rank one is invertible

Let $R$ be a [commutative ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $M$ be a [finitely presented](../../modules/nakayama-and-finite-modules/finite-presentation.md) $R$-module such that, for every [prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md) $\mathfrak p$ of $R$, the [localization](../../../Algebra/modules/module-localization.md) $M_{\mathfrak p}$ is a [free](../../../LinearAlgebra/bases-and-dimension/free-module.md) $R_{\mathfrak p}$-module of rank $1$. Then $M$ is invertible: the [functor](../../../CategoryTheory/categories-and-functors/functor.md) $N \mapsto M \otimes_R N$ from $R$-modules to $R$-modules is an [equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Prime ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Finite presentation of a module](../../modules/nakayama-and-finite-modules/finite-presentation.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

None.

## Expansion

- Define an $R$-module $M$ to be finite locally free of rank $r$ if some family of elements $f_i\in R$, $i\in I$, generates the unit ideal and satisfies $M_{f_i}\cong R_{f_i}^{\oplus r}$ for every $i$ (Stacks Project, Algebra, Definition 10.78.1).
- Prove that a finitely presented $R$-module $M$ such that $M_{\mathfrak p}$ is free for every prime ideal $\mathfrak p$ of $R$ is finite locally free (The Stacks project authors, 2026, Algebra, Lemma 10.78.2).
- Prove that a finite locally free $R$-module of rank $1$ is invertible (The Stacks project authors, 2026, More on Algebra, Lemma 15.119.2).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.78 (Finite projective modules), Definition 10.78.1 and Lemma 10.78.2, <https://stacks.math.columbia.edu/tag/00NV>.
- The Stacks Project, version a04446e (28 July 2026), Section 15.119 (Picard groups of rings), Definition 15.119.1 and Lemma 15.119.2, <https://stacks.math.columbia.edu/tag/0AFW>.
