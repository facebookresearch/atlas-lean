# Jiang–Vardy improvement of the Gilbert–Varshamov bound

The maximum size of a binary code of length n and minimum distance d exceeds the Gilbert–Varshamov bound by a factor proportional to n, for every d up to 0.499n.

**Theorem (Jiang–Vardy, 2004).** Let $A_2(n, d)$ be the maximum size of a binary code of length $n$ and minimum Hamming distance $d$, and let $V(n, r) = \sum_{i=0}^{r} \binom{n}{i}$. For every $\delta \le 0.499$ there is a constant $c > 0$ such that for all $n$ and all $d \le \delta n$,

$$
A_2(n, d) \ge c\, \frac{2^n}{V(n, d - 1)}\, \log_2 V(n, d - 1).
$$

Since $\log_2 V(n, d-1) = \Theta(n)$ for $d = \Theta(n)$, this improves the Gilbert–Varshamov bound $A_2(n, d) \ge 2^n / V(n, d-1)$ by a factor linear in $n$.

## Expansion

Consider the graph on $\{0,1\}^n$ joining words at distance less than $d$; codes are independent sets. The graph is regular of degree $D = V(n, d-1) - 1$, and the key estimate shows that the neighborhood of each vertex spans few triangles (the number of triangles through a vertex is at most $D^{2-\gamma}$). The Ajtai–Komlós–Szemerédi bound for locally sparse graphs then gives an independent set of size $\Omega\bigl((2^n/D)\log D\bigr)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Independent sets in graphs with few triangles (Ajtai–Komlós–Szemerédi).
- Counting triangles in the Hamming distance graph.

## Depends on

- [Gilbert–Varshamov bound](../bounds-on-code-size/exists-code-pow-le-card-mul-sum.md)

## Proof depends on

- [Gilbert–Varshamov bound](../bounds-on-code-size/exists-code-pow-le-card-mul-sum.md)
- [Hamming bound](../bounds-on-code-size/hamming-sphere-packing-bound.md)

## Sources

- T. Jiang and A. Vardy, "Asymptotic improvement of the Gilbert–Varshamov bound on the size of binary codes", *IEEE Transactions on Information Theory* 50(8) (2004), 1655–1664, [doi:10.1109/TIT.2004.831751](https://doi.org/10.1109/TIT.2004.831751) (main theorem).
