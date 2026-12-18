# In ZF, every well-ordered set is order-isomorphic to a unique von Neumann ordinal

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory (ZF), including every instance of the separation and replacement schemata. ZF proves the sentence: for every set $A$ and every well-ordering $<$ of $A$ there is exactly one von Neumann ordinal $\alpha$ such that $(A, <)$ is order-isomorphic to $(\alpha, \in)$. This $\alpha$ is the **order type** $\operatorname{ord}(A, <)$ of $(A, <)$. The existence part uses the replacement schema; the statement is about derivability in ZF, not about ambient sets.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

- [In ZF, a set is a von Neumann ordinal exactly when it is a transitive set of von Neumann ordinals](zf-transitive-set-of-ordinals-is-ordinal.md), for the domain of the isomorphism being an ordinal
- In ZF: no well-ordering is order-isomorphic to one of its proper initial segments, an isomorphism of well-orderings restricts to isomorphisms of their initial segments, and two von Neumann ordinals that are order-isomorphic are equal.

## Remarks

- Mathlib relates its type of ordinals to the von Neumann ordinals of its model `ZFSet` of ZF by the order isomorphism `Ordinal.toZFSetIso`. That is a statement about a model in classical foundations, not a ZF derivation, so it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.9, Theorem 10.26 (every well-ordering is isomorphic to a unique ordinal), pp. 145–146, proved in ZF⁻ with Replacement from Corollary 10.19, Lemma 10.10, Lemma 10.11 and Proposition 10.23, and Definition 10.27 (order type), p. 146. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
