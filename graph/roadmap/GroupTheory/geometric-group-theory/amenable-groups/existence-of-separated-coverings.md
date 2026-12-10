# Existence of $E$-tilings

Let $G$ be a group and $E\subseteq G$ a finite nonempty set. There is an [$E$-tiling](separated-covering-sets.md) $T$ for which the enlarged shape can be chosen as $E'=EE^{-1}$:

$$
(tE)_{t\in T}\text{ are pairwise disjoint},\qquad
G=\bigcup_{t\in T}tEE^{-1}.
$$


## Proof sketch

By Zorn's lemma there is a set $T\subseteq G$ maximal among the sets whose translates $tE$ are pairwise disjoint. By maximality, for every $g\in G$ some $t\in T$ satisfies $gE\cap tE\ne\varnothing$. Writing $ge=tf$ with $e,f\in E$ gives $g=tfe^{-1}\in tEE^{-1}$.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.3, existence argument following Example 5.14. The source uses a maximal disjoint family obtained by Zorn's lemma.
