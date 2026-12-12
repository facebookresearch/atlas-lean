# In ZF, a proper initial segment of a well-ordering has a smaller order type

Use the first-order language of set theory with equality and membership, and Zermelo–Fraenkel set theory (ZF). For a well-ordering $<$ of a set $A$ and $a \in A$, write $A_a = \{x \in A : x < a\}$ for the proper initial segment below $a$, well-ordered by the restriction $<_a$ of $<$. ZF proves the sentence: for well-orderings $(A, <)$ and $(B, \lessdot)$,

$$
\operatorname{ord}(A, <) \in \operatorname{ord}(B, \lessdot) \iff (A, <) \text{ is order-isomorphic to } (B_b, \lessdot_b) \text{ for some } b \in B.
$$

In particular, for every $b \in B$ the order type of $(B_b, \lessdot_b)$ is a member of the order type of $(B, \lessdot)$. The statement is about derivability in ZF, not about ambient sets.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [In ZF, every well-ordered set is order-isomorphic to a unique von Neumann ordinal](zf-well-ordering-isomorphic-to-unique-ordinal.md), for the order types

## Proof depends on

- In ZF: an isomorphism $f \colon \beta \to (B, \lessdot)$ from a von Neumann ordinal restricts, for $\alpha \in \beta$, to an isomorphism from $\alpha$ onto $(B_{f(\alpha)}, \lessdot_{f(\alpha)})$; and every member of a von Neumann ordinal is the set of the smaller members.

## Remarks

- For Mathlib's ordinals, the order type of an initial segment of a well-order is below the order type of the whole: `Ordinal.typein_lt_type`. That is a statement about ambient types in classical foundations, not a ZF derivation, so it is not this page's declaration.

## Sources

- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.9, Corollary 10.28, pp. 146–147, whose second clause is the displayed equivalence, proved from Proposition 10.7, Lemma 10.10 (p. 137: an isomorphism of well-orderings restricts to an isomorphism of the initial segments below an element and its image) and Corollary 10.15. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
