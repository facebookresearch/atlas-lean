# Nisan–Wigderson: rank versus communication complexity

Nisan and Wigderson exhibited Boolean matrices whose communication complexity exceeds a power of the log-rank greater than one, and reduced the log-rank conjecture to monochromatic rectangles.

**Theorem (Nisan–Wigderson, 1995).** There is an infinite family of Boolean matrices $M_n$ with deterministic communication complexity $D(M_n) \ge (\log_2 \mathrm{rank}_{\mathbb{R}}(M_n))^{\log_3 6 - o(1)}$, where $\log_3 6 \approx 1.63$. Moreover the log-rank conjecture ($D(M) \le (\log \mathrm{rank}\, M)^{O(1)}$ for all Boolean $M$) holds if and only if every Boolean matrix of rank $r$ contains a monochromatic rectangle covering a $2^{-(\log r)^{O(1)}}$ fraction of its entries.

## Expansion

For the separation, take a Boolean function $g$ on $k$ bits with small real degree relative to its sensitivity (Kushilevitz's function on $6$ bits of degree $3$), iterate it to obtain $f$ on $6^t$ bits of degree $3^t$ and sensitivity $6^t$, and form $M(x, y) = f(x \wedge y)$. Its rank is at most the number of monomials, $\le (6^t)^{3^t}$, while its communication complexity is at least that of disjointness restricted by sensitivity. The equivalence follows by recursively partitioning along large monochromatic rectangles, each step reducing rank.

Key unstated prerequisites needed before this node is ready for formalization:

- Real degree and sensitivity of Boolean functions and their composition.
- Rank of matrices of the form $f(x \wedge y)$ in terms of the monomial support of $f$.

## Depends on

- [Rank lower bound for the communication complexity](../deterministic-communication-protocols/rank-le-two-pow-comm-complexity.md)
- [Lovett's $O(\sqrt{r} \log r)$ upper bound on communication complexity from rank](../query-and-communication-measures/query-communication-and-boolean-frontiers/lovett-square-root-log-rank-bound.md)

## Proof depends on

- [Rank lower bound for the communication complexity](../deterministic-communication-protocols/rank-le-two-pow-comm-complexity.md)
- [Lovett's $O(\sqrt{r} \log r)$ upper bound on communication complexity from rank](../query-and-communication-measures/query-communication-and-boolean-frontiers/lovett-square-root-log-rank-bound.md)

## Sources

- N. Nisan and A. Wigderson, "On rank vs. communication complexity", Combinatorica 15(4) (1995), 557–565, [doi:10.1007/BF01192527](https://doi.org/10.1007/BF01192527) (main theorem, stated in the abstract and Section 1).
