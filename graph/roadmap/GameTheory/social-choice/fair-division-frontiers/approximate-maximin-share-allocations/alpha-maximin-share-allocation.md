# Alpha-maximin share allocation

Let $N$ be a nonempty finite set of agents and $M$ a finite set of indivisible goods, possibly empty. Agent $i$ assigns each good $g$ a real value $v_i(g)$ and values a bundle by the sum of its item values. A complete allocation partitions $M$ into one bundle per agent; some bundles may be empty. The maximin share $\mu_i$ is the largest, over all such partitions, of the value to $i$ of the least valuable bundle.

A complete allocation $X$ is $\alpha$-MMS if every item value is nonnegative, $0 < \alpha \le 1$, and each agent $i$ receives a bundle $X_i$ worth at least $\alpha\mu_i$. It is MMS if it is $1$-MMS. Thus an out-of-range factor never satisfies the approximate predicate, even if every share is zero.

## Expansion

Statement prerequisites:

- [Maximin share](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/maximin-share.md)

## Sources

- D. Kurokawa, A. D. Procaccia and J. Wang, [Fair Enough: Guaranteeing Approximate Maximin Shares](https://procaccia.info/wp-content/uploads/2020/03/mms.pdf), *Journal of the ACM* 65(2) (2018), §1.1, pp. 8:2–8:3 (the additive model and multiplicative guarantee).
