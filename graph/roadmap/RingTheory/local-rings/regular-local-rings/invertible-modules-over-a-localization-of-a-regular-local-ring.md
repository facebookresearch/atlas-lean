# Invertible modules over the localization of a regular local ring at one element are trivial

Let $R$ be a [regular local ring](regular-local-ring.md), let $f \in R$, and let $R_f$ be the [localization](../../../Algebra/modules/module-localization.md) of $R$ at the powers of $f$. Then every invertible $R_f$-module $L$ is isomorphic to $R_f$. Here an $R_f$-module $L$ is invertible if the [functor](../../../CategoryTheory/categories-and-functors/functor.md) $N \mapsto L \otimes_{R_f} N$ from $R_f$-modules to $R_f$-modules is an [equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md).

## Depends on

- [Regular local ring](regular-local-ring.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md)

## Proof depends on

None.

## Expansion

- Define finite locally free modules of rank $r$ (Stacks Project, Algebra, Definition 10.78.1).
- Prove that an invertible module over a ring is finite locally free of rank $1$ (Stacks Project, More on Algebra, Lemma 15.119.2).
- Prove that for every finite $R_f$-module $L$ there is a finite $R$-module $M$ with $M_f \cong L$ (Stacks Project, Algebra, Lemma 10.126.3).
- Prove that every finite module over a regular local ring has a finite resolution by finite [free modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) (Stacks Project, Algebra, Proposition 10.110.1).
- Define the group $K_0(A)$ of a ring $A$ (Stacks Project, Algebra, Section 10.55).
- Prove that if a finite projective $A$-module $L$ has a finite resolution $0 \to F_m \to \cdots \to F_0 \to L \to 0$ by finite free $A$-modules, then $[L] = \sum_{i=0}^{m} (-1)^i [F_i]$ in $K_0(A)$ (Stacks Project, More on Algebra, Lemma 15.121.1).
- Define the Picard group $\operatorname{Pic}(A)$ of a ring $A$, the group of isomorphism classes of invertible $A$-modules under tensor product (Stacks Project, More on Algebra, Section 15.119).
- Prove that there is a [group homomorphism](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md) $K_0(A) \to \operatorname{Pic}(A)$ sending the class of each invertible $A$-module to its isomorphism class (Stacks Project, More on Algebra, Lemma 15.120.7).

## Sources

- The Stacks Project, Section 15.123 (A regular local ring is a UFD), Lemma 15.123.1, <https://stacks.math.columbia.edu/tag/0AFZ>.
