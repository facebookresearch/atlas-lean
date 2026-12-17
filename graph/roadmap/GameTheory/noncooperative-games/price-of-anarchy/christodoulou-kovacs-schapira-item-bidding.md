# Christodoulou–Kovács–Schapira: Bayes–Nash equilibria of simultaneous second-price auctions with XOS bidders

When each of m items is sold by its own second-price auction and bidders have independent fractionally subadditive (XOS) valuations, every Bayes–Nash equilibrium, pure or mixed, in which bids never exceed values bundle by bundle has expected welfare at least half the expected optimum; the factor 2 is tight.

**Theorem (Christodoulou, Kovács and Schapira, 2016).** Let $m \ge 1$ items be sold to $n \ge 1$ bidders by $m$ simultaneous second-price auctions: each bidder $i$ submits a bid vector $b_i \in \mathbb R^m_{\ge 0}$, each item is allocated to a highest bidder on it (ties broken by any fixed rule) at a price equal to the highest bid of the other bidders on it, and bidder $i$, winning the set $X_i(b)$, has utility $v_i(X_i(b)) - \sum_{j \in X_i(b)} \max_{k \ne i} b_k(j)$. Each valuation $v_i$ is fractionally subadditive, $v_i(S) = \max_{a \in \mathcal A_i} \sum_{j \in S} a(j)$ for a finite set $\mathcal A_i$ of nonnegative additive functions, and is drawn from a finite set $V_i$ according to a distribution $D_i$, independently across bidders. A bid vector $b_i$ is *non-overbidding* for $v_i$ if $\sum_{j \in S} b_i(j) \le v_i(S)$ for every $S \subseteq [m]$. Let $\mathrm{OPT}(v)$ be the maximum of $\sum_i v_i(S_i)$ over partitions of the items into bundles $S_1, \dots, S_n$.

1. If $B = (B_1, \dots, B_n)$ is a Bayes–Nash equilibrium in bidding functions (each $B_i$ maps every $v_i \in V_i$ to a bid that maximizes $i$'s expected utility given the others' bidding functions and independent valuations) such that every $B_i(v_i)$ is non-overbidding for $v_i$, then $\mathbb E[\mathrm{OPT}(v)] \le 2\, \mathbb E\bigl[\sum_i v_i(X_i(B(v)))\bigr]$.
2. The same bound holds for mixed Bayes–Nash equilibria in which, for every bidder $i$ and every valuation $v_i$, the mixed bid is a distribution over bid vectors that are non-overbidding for $v_i$.
3. The factor $2$ cannot be improved, even with full information: with two items and two such bidders there is a pure Nash equilibrium with non-overbidding bids and half the optimal welfare.

## Expansion

Fix a valuation profile $v$, an optimal allocation $(O^v_1, \dots, O^v_n)$ and, for each bidder, an additive function $a_i \in \mathcal A_i$ with $a_i(O^v_i) = v_i(O^v_i)$ (set to $0$ outside $O^v_i$). The deviation of bidder $i$ with valuation $v_i$ is the pure bid $a_i$. The key lemma charges this deviation to the highest competing bids: against any bids $b_{-i}$ of the others, $u_i(a_i, b_{-i}) \ge v_i(O^v_i) - \sum_{j \in O^v_i} \max_{k \ne i} b_k(j)$. Indeed, bidder $i$ wins items of $O^v_i$ only where $a_i(j)$ is at least the highest competing bid, and wins items outside $O^v_i$ only at price $0$; summing $a_i(j)$ minus the price over won items and comparing with the unwon items, where $a_i(j)$ is at most the highest competing bid, gives the inequality for every tie-breaking rule. Using the equilibrium condition against this deviation, taking expectations over the others' independent valuations, and replacing the highest competing bids by the highest bids gives $v_i(O^v_i) \le \mathbb E[v_i(X_i)] + \mathbb E[\sum_{j \in O^v_i} \max_k b_k(j)]$.

Summing over bidders and taking the expectation over $v$, the first terms add up to the expected equilibrium welfare. The second terms add up to the expected sum over all items of the highest bid, which equals the expected sum over bidders of their own bids on the items they win; by non-overbidding on the won set $X_i$ this is at most the expected equilibrium welfare. Hence the expected optimum is at most twice the expected welfare. For mixed equilibria the same inequalities hold after taking expectations over the bidders' randomization.

Key unstated prerequisites needed before this node is ready for formalization:

- Fractionally subadditive valuations as maxima of finitely many nonnegative additive functions, and a supporting additive function for a given bundle.
- Bayes–Nash equilibria of simultaneous item auctions with independent finite valuation distributions, in pure bidding functions and in mixed strategies.
- The deviation lemma bounding the utility of bidding a supporting additive function by value minus the highest competing bids, for an arbitrary tie-breaking rule.
- The identity between the sum of highest bids and the sum of winning bids, and its bound by welfare under non-overbidding on won sets.

## Depends on

- [XOS valuations](../../mechanism-design/combinatorial-auctions/is-xos-2.md)
- [Bayesian Nash equilibrium](../extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md)

## Proof depends on

- [XOS valuations](../../mechanism-design/combinatorial-auctions/is-xos-2.md)
- [Bayesian Nash equilibrium](../extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md)

## Sources

- George Christodoulou, Annamária Kovács and Michael Schapira, "Bayesian Combinatorial Auctions", *Journal of the ACM* 63(2), 2016, 1–19, [https://doi.org/10.1145/2835172](https://doi.org/10.1145/2835172) (main theorem on Bayes–Nash equilibria of simultaneous second-price auctions, stated in the abstract).
- George Christodoulou, Annamária Kovács and Michael Schapira, "Bayesian Combinatorial Auctions", authors' accepted version, University of Liverpool repository, [https://livrepository.liverpool.ac.uk/3004766/1/bayesianACMrevised.pdf](https://livrepository.liverpool.ac.uk/3004766/1/bayesianACMrevised.pdf) (Section 2.1, Definition 2.1; Section 2.2, Lemma 2.2, Theorem 2.3, Theorem 2.4 and Example 2.5).
