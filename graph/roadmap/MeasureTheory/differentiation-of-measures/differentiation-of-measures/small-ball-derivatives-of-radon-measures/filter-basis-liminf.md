# Limit inferior along a filter basis

Let $L$ be a complete lattice, $X,I$ sets, $u:X\to L$ a function and $\mathcal F$ a filter on $X$. Let $P$ be a predicate on $I$ and $(B_i)_{i\in I}$ a family of subsets of $X$. Suppose these sets with $P(i)$ form a basis: $A\in\mathcal F$ exactly when $B_i\subseteq A$ for some $i$ satisfying $P(i)$. Then

$$
\liminf_{\mathcal F}u=\sup_{i:\,P(i)}\ \inf_{x\in B_i}u(x).
$$

The filter may contain the empty set. An empty infimum is the greatest element of $L$, and an empty supremum is the least.
