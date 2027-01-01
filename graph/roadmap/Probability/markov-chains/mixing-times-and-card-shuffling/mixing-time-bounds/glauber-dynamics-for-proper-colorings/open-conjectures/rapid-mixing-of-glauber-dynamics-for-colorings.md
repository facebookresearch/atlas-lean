# Rapid mixing of Glauber dynamics for proper colorings when $q \ge \Delta + 2$

For every graph $G$ on $n$ vertices with maximum degree $\Delta$ and every $q \ge \Delta + 2$, is the mixing time of the Glauber dynamics on proper $q$-colorings of $G$ bounded by a polynomial in $n$? Jerrum conjectured this, and rapid mixing is known for $q > (11/6 - \varepsilon_0)\Delta$ with a small constant $\varepsilon_0 > 0$.

Let $G = (V, E)$ be a finite simple graph with $n = |V| \ge 1$ vertices and maximum degree $\Delta \ge 1$, and let $q \ge \Delta + 2$. Let $\Omega$ be the set of proper $q$-colorings $\sigma : V \to \{1, \dots, q\}$, which is nonempty since $q > \Delta$. One step of the *Glauber dynamics* from $\sigma \in \Omega$ picks a vertex $v \in V$ and a color $a \in \{1, \dots, q\}$ uniformly and independently, and recolors $v$ with $a$ if no neighbor of $v$ has color $a$; otherwise it stays at $\sigma$. For $q \ge \Delta + 2$ this chain is irreducible and aperiodic on $\Omega$ with the uniform distribution $\pi$ as stationary distribution. Its mixing time is

$$
\tau(G, q) = \min\left\{ t \ge 0 : \max_{\sigma \in \Omega} \lVert P^t(\sigma, \cdot) - \pi \rVert_{\mathrm{TV}} \le \tfrac{1}{4} \right\}.
$$

**Conjecture (Jerrum).** There is a polynomial $p$ such that $\tau(G, q) \le p(n)$ for every graph $G$ with $n$ vertices and maximum degree $\Delta$ and every $q \ge \Delta + 2$. The expected strength is $\tau(G, q) = O(n \log n)$ for fixed $q$ and $\Delta$.

The condition $q \ge \Delta + 2$ cannot be lowered to $q = \Delta + 1$: for the complete graph on $\Delta + 1$ vertices every proper coloring is frozen and the chain is not irreducible.

## Depends on

None.

## Proof depends on

None.

## What would settle it

A polynomial bound on $\tau(G, q)$ for all $G$ and all $q \ge \Delta + 2$ proves the conjecture, extending the [rapid mixing for $q > 2\Delta$](../glauber-coloring-rapid-mixing.md) behind [Jerrum's approximate counting of colorings](../approximate-counting-of-colorings.md). A family of graphs with $q \ge \Delta + 2$ and mixing time growing faster than every polynomial in $n$ refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Jerrum proved $O(n \log n)$ mixing for fixed $q$ and $\Delta$ with $q > 2\Delta$. Vigoda proved polynomial mixing for $q > \tfrac{11}{6}\Delta$, and Chen, Delcourt, Moitra, Perarnau and Postle improved the threshold to $(\tfrac{11}{6} - \varepsilon_0)\Delta$ for a small absolute constant $\varepsilon_0 > 0$.

## Sources

- M. Jerrum, "A very simple algorithm for estimating the number of $k$-colorings of a low-degree graph", *Random Structures & Algorithms* 7 (1995).
- E. Vigoda, "Improved bounds for sampling colorings", *Journal of Mathematical Physics* 41 (2000).
- S. Chen, M. Delcourt, A. Moitra, G. Perarnau and L. Postle, "Improved bounds for randomly sampling colorings via linear programming", SODA (2019); arXiv:1810.12980.
- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017.
