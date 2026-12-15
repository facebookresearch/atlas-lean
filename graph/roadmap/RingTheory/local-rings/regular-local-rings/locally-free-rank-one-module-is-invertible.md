# A finitely presented module that is locally free of rank one is invertible

Let $R$ be a commutative ring and let $M$ be a finitely presented $R$-module such that, for every [prime ideal](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md) $\mathfrak p$ of $R$, the [localization](../../../Algebra/modules/module-localization.md) $M_{\mathfrak p}$ is a free $R_{\mathfrak p}$-module of rank $1$. Then $M$ is invertible: the functor $N \mapsto M \otimes_R N$ from $R$-modules to $R$-modules is an equivalence of categories.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Prime ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

None.

## Expansion

- Define finite locally free modules of rank $r$ (Stacks Project, Algebra, Definition 10.78.1).
- Prove that a finitely presented $R$-module $M$ such that $M_{\mathfrak p}$ is free of rank $1$ for every prime ideal $\mathfrak p$ of $R$ is finite locally free of rank $1$ (Stacks Project, Algebra, Lemma 10.78.2).
- Prove that a finite locally free $R$-module of rank $1$ is invertible (Stacks Project, More on Algebra, Lemma 15.119.2).

## Sources

- The Stacks Project, Section 10.78 (Finite projective modules), Definition 10.78.1 and Lemma 10.78.2, <https://stacks.math.columbia.edu/tag/00NV>.
- The Stacks Project, Section 15.119 (Picard groups of rings), Definition 15.119.1 and Lemma 15.119.2, <https://stacks.math.columbia.edu/tag/0AFW>.
