# In ZF, no von Neumann ordinal is a member of itself

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory (ZF). ZF proves the sentence: for every von Neumann ordinal $\alpha$, $\alpha \notin \alpha$. The statement is about derivability in ZF, not about ambient sets. Its proof needs no Foundation: $\in$ well-orders $\alpha$, so it is irreflexive on $\alpha$, and $\alpha \in \alpha$ would make $\alpha$ a member of $\alpha$ with $\alpha \in \alpha$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

None among the pages.

## Remarks

- Mathlib states that no member of its model `ZFSet` of ZF is a member of itself as `ZFSet.mem_irrefl`. That is a statement about a model in classical foundations, not a ZF derivation, so it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.6, Corollary 10.18, p. 142, whose second sentence gives $\alpha \notin \alpha$ for every ordinal $\alpha$, proved like Proposition 10.2 from the definition of an ordinal (Definition 10.13, p. 139). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
