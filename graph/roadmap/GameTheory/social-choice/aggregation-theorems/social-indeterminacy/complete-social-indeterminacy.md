# Complete social indeterminacy

For each $k\in\mathbb N$, let $N_k$ be a set of voters and let $v_k$ assign a real worth to each of its coalitions, with $v_k(\emptyset)=0$. The sequence leads to **complete social indeterminacy** if for every finite set $A$ of alternatives and every tournament $T$ on $A$ there is an index $k_0$ such that for every $k\ge k_0$ some profile of strict linear orders $(R_i)_{i\in N_k}$ on $A$ satisfies

$$
a\,T\,b \quad\Longleftrightarrow\quad v_k(\{i\in N_k : a\,R_i\,b\})=1
$$

for all $a,b\in A$. Thus $T$ belongs to the [image of the social welfare function](social-welfare-image.md) for each such $k$. The index may depend on $A$ and $T$, and the profile may depend on $k$.

A tournament has no loops and relates each pair of distinct alternatives in exactly one direction. For zero or one alternative the only tournament is the empty relation.

## Sources

- Background for strong simple games: G. Kalai, [“Social Indeterminacy”](https://doi.org/10.1111/j.1468-0262.2004.00543.x), *Econometrica* 72(5) (2004), 1565–1581, Definition 1.4 (not read; unverified).
