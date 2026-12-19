# Maximin share allocations need not exist

Let agent $i$ [value](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/value.md) each set $S$ of goods additively, at $v_i(S) = \sum_{g \in S} v_i(g)$, and let $\mu_i$ be her [maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md): the maximum, over all allocations of the goods to the agents, of the smallest value $v_i(S)$ of a bundle $S$ of the allocation. In [Feige, Sapir and Tauber's instance of three agents and nine goods](../nine-goods-valuation.md):

1. every value is nonnegative;
2. every agent's maximin share is $40$;
3. every allocation gives some agent at most $39$, which is $\tfrac{39}{40}$ of her maximin share;
4. so every allocation gives some agent less than her maximin share: the instance has no MMS allocation.

## Sources

- U. Feige, A. Sapir, L. Tauber, "A tight negative example for MMS fair allocations", WINE 2021, Lecture Notes in Computer Science, Springer, 2022, 355–372, arXiv:2104.04977; locators follow arXiv:2104.04977v2: Section 1.1, Theorem 1, and Section 2, its proof, which gives the instance, in which the maximin share of every agent is $40$, and states the fraction $\tfrac{39}{40}$.
