# Finite-quotient reduction for nontrivial reduced words

Let $G_1$ and $G_2$ be [residually finite](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md) [groups](../../group-basics/group.md) and let $w \ne 1$ be a reduced word — a finite sequence $g_1 g_2 \dotsm g_n$ of nontrivial elements, each from $G_1$ or $G_2$, with consecutive elements from different factors (the standard definition the source uses) — in the [free product](free-product.md) $G_1 \ast G_2$ containing letters from both $G_1$ and $G_2$. Write $A_i$ for the set of elements of $G_i$ appearing in $w$. Then there are finite groups $C_1$ and $C_2$ and surjective [homomorphisms](../../semigroups-and-monoids/group-homomorphism.md) $\varphi_1 \colon G_1 \twoheadrightarrow C_1$ and $\varphi_2 \colon G_2 \twoheadrightarrow C_2$ such that each $\varphi_i$ maps every element of $A_i$ to a non-identity element, each $\varphi_i$ is injective on $A_i$, and the induced surjective homomorphism $\varphi \colon G_1 \ast G_2 \twoheadrightarrow C_1 \ast C_2$ with $\varphi|_{G_i} = \varphi_i$ maps $w$ to a nontrivial element of $C_1 \ast C_2$.

## Depends on

- [Group](../../group-basics/group.md)
- [Free product of monoids and groups](free-product.md)
- [Residually finite groups](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md)
- [Multiplication-preserving maps and group homomorphisms](../../semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Free product of monoids and groups](free-product.md)
- [Residually finite groups](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md)

## Sources

- Federico Berlai, *Residual properties of free products*, Communications in Algebra 44(7) (2016), 2959-2980, DOI 10.1080/00927872.2015.1065858, proof of Theorem 1.1 in Section 3.
- Open copy: [arXiv:1405.0244v2](https://arxiv.org/abs/1405.0244v2).
