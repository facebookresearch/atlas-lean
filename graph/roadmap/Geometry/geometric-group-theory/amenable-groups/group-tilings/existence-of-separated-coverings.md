# Existence of $E$-tilings

Let $G$ be a group and $E\subseteq G$ a finite nonempty set. There is an [$E$-tiling](separated-covering-sets.md) $T$ for which the enlarged shape can be chosen as $E'=EE^{-1}$:

$$
(tE)_{t\in T}\text{ are pairwise disjoint},\qquad
G=\bigcup_{t\in T}tEE^{-1}.
$$


## Proof sketch

By Zorn's lemma, take a set $T\subseteq G$ maximal among the sets whose translates $tE$, $t\in T$, are pairwise disjoint: such sets exist, $\{1_G\}$ being one, and the union of a chain of them is again one. For $g\in G$, maximality gives some $t\in T$ with $gE\cap tE\ne\varnothing$; writing $ge=tf$ with $e,f\in E$ gives $g=tfe^{-1}\in tEE^{-1}$. So the sets $tEE^{-1}$, $t\in T$, cover $G$, and $E'=EE^{-1}$ is finite.

## Remarks

For a countable group the same conclusion follows without Zorn's lemma: enumerate $G$ and keep an element whenever its translate of $E$ is disjoint from the translates kept earlier.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.3, p. 22, existence argument following Example 5.14. The proof sketch follows the source's argument, a maximal disjoint family obtained by Zorn's lemma; the remark's greedy construction needs countability.
