# Mirrokni–Schapira–Vondrák: tight value-query lower bounds for welfare maximization

In combinatorial auctions accessed only by value queries, beating the 1 − (1 − 1/k)^k factor for k submodular bidders, or the 1/m^(1/2−ε) factor for XOS bidders, requires exponentially many queries, even with unbounded computation; for superadditive bidders log^(1+ε) m/m needs superpolynomially many.

**Theorem (Mirrokni, Schapira and Vondrák, 2008).** $m$ items are partitioned among $k$ bidders with normalized monotone valuations $v_i : 2^M \to \mathbb R_{\ge 0}$, to maximize $\sum_i v_i(S_i)$; an algorithm, possibly randomized and with unbounded running time, accesses the valuations only through value queries $S \mapsto v_i(S)$, and only its number of queries is counted.

1. (submodular) For every fixed $\beta > 0$ and every fixed $k \ge 2$, every $(1 - (1 - 1/k)^k + \beta)$-approximation algorithm for $m$ items and $k$ bidders with submodular valuations either uses $e^{\Omega(m)}$ value queries or fails with high probability (the constant in $\Omega$ depends on $\beta$ and $k$). Consequently, for every fixed $\varepsilon > 0$ no algorithm achieves a $(1 - 1/e + \varepsilon)$-approximation for an arbitrary number of bidders with a subexponential number of value queries.
2. (XOS) For every fixed $\varepsilon > 0$, a $1/m^{1/2 - \varepsilon}$-approximation for fractionally subadditive (XOS) valuations, $v(S) = \max_{a \in \mathcal A} a(S)$ for a finite set $\mathcal A$ of nonnegative additive valuations, requires exponentially many value queries; the hard instances have $k = \sqrt m$ bidders. Since XOS valuations are subadditive, the same holds for subadditive valuations.
3. (superadditive) For every $\varepsilon > 0$, a $(\log^{1+\varepsilon} m)/m$-approximation for min-linear valuations, a class of superadditive valuations ($v(S) + v(T) \le v(S \cup T)$ for disjoint $S, T$), requires a superpolynomial number of value queries; hence the same holds for superadditive valuations.

In all three items the hard instances can be taken with the same valuation for all bidders. The bounds of items 1 and 2 hold for families of instances in the stated regimes of $k$ and $m$, not for every number of bidders: with a single bidder the welfare problem is trivial.

## Expansion

For item 1 the ground set is partitioned into $k$ equal parts at random, and two smooth monotone submodular functions $\tilde f, \tilde g$ of the fractions $x_i = |S \cap X_i|/|X_i|$ are constructed that agree whenever all $x_i$ are within a small $\eta$ of each other, and they define set functions on the parts (Lemmas 2.3–2.4). A query $S$ of size $s$ is unbalanced only with probability $e^{-\Omega(m)}$, by concentration of the hypergeometric fractions, so with fewer than exponentially many queries the algorithm cannot distinguish the two instances, whose optimal welfares differ by more than the factor $1 - (1 - 1/k)^k + \beta$. Letting $k$ grow gives Corollary 2.2.

For item 2, with $k = \sqrt m$ bidders, each bidder's valuation is a maximum of a scaled additive valuation and indicator-additive valuations $a_T$ of hidden random sets $T$; distinguishing these from valuations without the hidden sets requires exponentially many value queries, while the welfare ratio is $O(m^{1/2 - 2\delta})$. These lower bounds are specific to value queries: with demand queries a $(1 - 1/e + \varepsilon)$-approximation for submodular valuations is possible with polynomially many queries.

Key unstated prerequisites needed before this node is ready for formalization:

- Value-query algorithms with unbounded computation, deterministic and randomized, and their query counts.
- Smooth submodular functions of the part fractions and the discretization lemma producing set functions.
- Concentration of $|S \cap X_i|/|X_i|$ for random partitions and the union bound over queries.
- Indicator-additive clauses on hidden random sets and the welfare gap of the XOS construction.

## Depends on

- [Value Query](../combinatorial-auctions/value-query.md)
- [XOS valuations](../combinatorial-auctions/is-xos-2.md)

## Proof depends on

- [Value Query](../combinatorial-auctions/value-query.md)
- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)
- [XOS valuations are subadditive](../combinatorial-auctions/subadditive.md)

## Sources

- Vahab Mirrokni, Michael Schapira and Jan Vondrák, "Tight information-theoretic lower bounds for welfare maximization in combinatorial auctions", *Proceedings of the 9th ACM Conference on Electronic Commerce (EC 2008)*, 2008, 70–77, [https://doi.org/10.1145/1386790.1386805](https://doi.org/10.1145/1386790.1386805) (Theorem 2.1 and Corollary 2.2 in Section 2; Lemmas 2.3–2.4; Definitions 3.1–3.2 and Theorem 3.1 in Section 3; Claim 4.1 and Theorem 4.1 in Section 4), read in the authors' version, [https://theory.stanford.edu/~jvondrak/data/alloc-bounds.pdf](https://theory.stanford.edu/~jvondrak/data/alloc-bounds.pdf).
