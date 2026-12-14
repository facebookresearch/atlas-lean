# Weighted envy-freeness up to one good

Throughout, $N = \{1, \dots, n\}$ is a finite set of agents and $M$ a finite set of indivisible goods; agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ with real [values](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/value.md) $v_i(g)$. Agents have entitlements $w_1, \dots, w_n$. An allocation $X$, which gives each good to exactly one agent, is weighted envy-free up to one good (WEF1) if every entitlement is positive, $w_1, \dots, w_n > 0$, and for all $i, j$ with $X_j \ne \emptyset$ there is $g \in X_j$ with

$$
\frac{v_i(X_i)}{w_i} \ge \frac{v_i(X_j \setminus \{g\})}{w_j}.
$$

## Related topics

- [Is WEF](is-wef.md): the allocation is weighted envy-free (WEF) if every entitlement is positive and $v_i(X_i)/w_i \ge v_i(X_j)/w_j$ for all $i, j$.
- [Is WEF1 iff is EF1 of equal entitlements](is-wef1-iff-is-ef1-of-equal-entitlements.md): for nonnegative valuations and equal positive entitlements, WEF1 coincides with [envy-freeness up to one good](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-ef1.md).

## Sources

- M. Chakraborty, A. Igarashi, W. Suksompong, Y. Zick, "Weighted Envy-Freeness in Indivisible Item Allocation", ACM Transactions on Economics and Computation 9(3) (2021); AAMAS 2020, arXiv:1909.10502. The source takes nonnegative values $v_i(g)$; the definition for real values is introduced here.
