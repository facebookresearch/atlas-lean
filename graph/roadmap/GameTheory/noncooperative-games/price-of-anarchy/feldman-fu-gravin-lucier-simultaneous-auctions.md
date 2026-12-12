# Feldman–Fu–Gravin–Lucier: Bayesian price of anarchy of simultaneous auctions with subadditive bidders

When m items are sold by simultaneous single-item auctions to bidders with independent subadditive valuations, every Bayes–Nash equilibrium of the first-price auctions has expected welfare at least half the optimum, and every one of the second-price auctions satisfying a no-overbidding condition has at least a quarter.

**Theorem (Feldman, Fu, Gravin and Lucier, 2013).** Let $m \ge 1$ items be sold to $n \ge 1$ bidders by simultaneous single-item auctions: bidder $i$ submits a bid vector $b_i \in \mathbb R^m_{\ge 0}$, each item goes to exactly one highest bidder on it (ties broken by a fixed rule), and the winner pays its own bid in the first-price format and the highest other bid in the second-price format. Valuations $v_i : 2^{[m]} \to \mathbb R_{\ge 0}$ are monotone, normalized and subadditive ($v_i(S \cup T) \le v_i(S) + v_i(T)$), and are drawn independently from distributions $\mathcal D_i$. Strategies may be mixed: $b_i(v_i)$ is a distribution over bid vectors. For a bid vector $b$ and a vector of prices $p$, write $W(b, p)$ for the set of items $j$ with $b(j) \ge p(j)$; this is the set used in the deviation lemma below, not the set awarded to a bidder. For a bid profile, let $X_i$ be the set of items actually awarded to bidder $i$ by the auction, including the tie rule. In the second-price format, bidder $i$ satisfies *weak no-overbidding* if, for each of its valuations $v_i$ and in expectation over the equilibrium bids, the value of its awarded set is at least the sum of its bids on that set, $\mathbb E[v_i(X_i)] \ge \mathbb E[\sum_{j \in X_i} b_i(j)]$, and *strong no-overbidding* if $\sum_{j \in S} b_i(j) \le v_i(S)$ for every bundle $S$ and every bid in the support.

1. In the first-price format, every mixed Bayes–Nash equilibrium has expected welfare at least $\frac12 \mathbb E[\mathrm{OPT}(v)]$.
2. In the second-price format, every mixed Bayes–Nash equilibrium in which every bidder satisfies weak (in particular, strong) no-overbidding has expected welfare at least $\frac14 \mathbb E[\mathrm{OPT}(v)]$.

Independence of the valuations is needed: with correlated valuations there are first-price equilibria whose welfare is a factor $\Omega(n^{1/6})$ below the optimum.

## Expansion

The deviations sample prices from the equilibrium itself. Let $\mathcal P$ be the distribution of the vector of highest competing bids faced by a bidder. The key lemma: for a subadditive valuation $v$ and any distribution $\mathcal D$ of price vectors, a bid vector $b$ drawn from $\mathcal D$ itself satisfies $\mathbb E_{b, p \sim \mathcal D}[v(W(b, p)) - \sum_{j} b(j)] \ge \frac12 v([m]) - \mathbb E_{p \sim \mathcal D}[\sum_j p(j)]$, with $b$ and $p$ independent; hence some fixed bid satisfies the same inequality. A bidder who uses such a bid could lose ties on items of $W(b, p)$; deviating instead to $b + \delta \mathbf 1$ wins every item of $W(b, p)$ and raises the bidder's payment by at most $m\delta$, and letting $\delta \to 0$ gives the bound with the inclusive set $W(b, p)$. Its proof uses the symmetry of the two samples: every item lies in $W(b,p)$ or in $W(p,b)$, so by subadditivity $v(W(b,p)) + v(W(p,b)) \ge v([m])$, while the subtracted total bid has the same expectation as the price total.

For the first-price bound, fix bidder $i$ with valuation $v_i$ and a profile $v^*_{-i}$ for the others (later drawn independently from their distributions), and let $O_i$ be the bundle of $i$ in an optimal allocation for $(v_i, v^*_{-i})$. Apply the lemma to $v_i$ restricted to $O_i$, with $\mathcal D$ the distribution of the highest competing bids on $O_i$ in the equilibrium; the resulting bid wins only items of $O_i$, so the equilibrium condition gives $\mathbb E[u_i] \ge \frac12 \mathbb E[v_i(O_i)] - \mathbb E[\sum_{j \in O_i} \max_{k \ne i} b_k(j)]$, and by independence the right side can be averaged over $v^*_{-i}$. Summing over bidders, the price terms are at most the expected sum of the highest bids, which in the first-price format is the expected revenue; since welfare equals total utility plus revenue, the expected welfare is at least half the expected optimum.

In the second-price format the same argument is run with a different deviation lemma, which produces a strongly no-overbidding bid with the same factor $\frac12$ (it samples a price vector and sets it to $0$ on a maximal bundle whose value is at most its price total). Summing gives total expected utility at least $\frac12 \mathbb E[\mathrm{OPT}] - \mathbb E[\sum_j \max_k b_k(j)]$. Since each item is awarded to exactly one highest bidder, the sum of the highest bids is $\sum_i \sum_{j \in X_i} b_i(j)$, the winners' own bids on their awarded sets, each item counted once; weak or strong no-overbidding bounds its expectation by the expected welfare $\mathbb E[\sum_i v_i(X_i)]$, and utility is at most welfare, so twice the expected welfare is at least $\frac12 \mathbb E[\mathrm{OPT}]$.

Key unstated prerequisites needed before this node is ready for formalization:

- Subadditive valuations and their restrictions to a bundle, and Bayes–Nash equilibria in mixed bid strategies with independent valuations.
- The price-sampling deviation lemma for a valuation, a distribution of price vectors and a bid drawn from that distribution, and its strongly no-overbidding variant with truncated prices.
- The identity between the sum of highest bids and revenue in the first-price format, and the bound of winning bids by welfare under weak no-overbidding in the second-price format.

## Depends on

- [Bayesian Nash equilibrium](../extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md)

## Proof depends on

- [Bayesian Nash equilibrium](../extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md)

## Sources

- Michal Feldman, Hu Fu, Nick Gravin and Brendan Lucier, "Simultaneous Auctions are (almost) Efficient", *Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013)*, 2013, 201–210, [https://doi.org/10.1145/2488608.2488634](https://doi.org/10.1145/2488608.2488634) (main theorems on first-price and second-price auctions with subadditive bidders, stated in the abstract).
- Michal Feldman, Hu Fu, Nick Gravin and Brendan Lucier, "Simultaneous Auctions are (almost) Efficient", arXiv version, [https://arxiv.org/abs/1209.4703v1](https://arxiv.org/abs/1209.4703v1) (Section 2 with Definitions 3, 6 and 7; Lemma 3 and Lemma 5; Theorem 6 for the first-price bound; Theorem 7 for the second-price bound; Appendix B for correlated valuations).
