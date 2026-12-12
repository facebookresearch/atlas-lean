# In ZF, a set is a von Neumann ordinal exactly when it is a transitive set of von Neumann ordinals

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory (ZF). A set $A$ is transitive when every member of $A$ is a subset of $A$, and a von Neumann ordinal is a transitive set well-ordered by $\in$. ZF proves the sentence: a set $A$ is a von Neumann ordinal if and only if $A$ is transitive and every member of $A$ is a von Neumann ordinal. The statement is about derivability in ZF, not about ambient sets.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

- In ZF: every member of a von Neumann ordinal is a von Neumann ordinal; every nonempty set of von Neumann ordinals has an $\in$-least member (transfinite induction); and any two von Neumann ordinals $\alpha$, $\beta$ satisfy $\alpha \in \beta$, $\alpha = \beta$ or $\beta \in \alpha$ (trichotomy).

## Remarks

- Mathlib states the corresponding characterization for its model `ZFSet` of ZF as `ZFSet.isOrdinal_iff_forall_mem_isOrdinal`. That is a statement about a model in classical foundations, not a ZF derivation, so it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.6, Corollary 10.19 (a set is an ordinal iff it is a transitive set of ordinals), p. 142, proved from Lemma 10.14, Theorem 10.16 (transfinite induction) and Theorem 10.17 (trichotomy), pp. 140–141, without Foundation. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
