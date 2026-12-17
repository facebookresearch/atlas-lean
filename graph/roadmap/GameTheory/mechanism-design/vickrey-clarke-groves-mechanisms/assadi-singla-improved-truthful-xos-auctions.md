# Assadi–Singla: universally truthful O((log log m)^3)-approximation for XOS bidders

For combinatorial auctions with n submodular, or more generally XOS, bidders and m items, there is a universally truthful mechanism that uses polynomially many value and demand queries and polynomial time and whose expected welfare is within a factor O((log log m)^3) of the optimum.

**Theorem (Assadi and Singla, 2019).** Let $M$ be a set of $m$ items and $N$ a set of $n$ bidders, each with a valuation $v_i : 2^M \to \mathbb R_{\ge 0}$ that is normalized ($v_i(\emptyset) = 0$), monotone and XOS: $v_i(S) = \max_{r \in [t]} a_r(S)$ for finitely many additive valuations $a_1, \dots, a_t$ (every submodular valuation is XOS). The mechanism accesses valuations only through value queries ($S \mapsto v_i(S)$) and demand queries (prices $p \mapsto$ some bundle in $\arg\max_S \{v_i(S) - \sum_{j \in S} p_j\}$). A randomized mechanism is *universally truthful* if it is a probability distribution over deterministic dominant-strategy truthful mechanisms. Then there are absolute constants $C, m_0$ and a universally truthful mechanism, FinalMechanism, that uses $\mathrm{poly}(m, n)$ value and demand queries and polynomial time and satisfies, for every $m \ge m_0$, every $n$ and every profile of such valuations,

$$
\mathbb E[\mathrm{val}(A)] \ge \frac{\mathrm{OPT}}{C (\log \log m)^3},
$$

where $A = (A_i)$ is the random allocation, $\mathrm{val}(A) = \sum_i v_i(A_i)$, and $\mathrm{OPT}$ is the optimal welfare. Under the extra assumption that all supporting prices of all clauses lie in $\{0\} \cup [\psi_{\min}, \psi_{\max}]$ with $\psi_{\max}/\psi_{\min} \le \mathrm{poly}(m)$ and $\psi_{\min}, \psi_{\max}$ known, the inner mechanism PriceLearningMechanism alone is universally truthful with the same guarantee using only $O(n)$ demand queries.

## Expansion

FinalMechanism runs, with probability $1/2$, a second-price auction of the grand bundle (implemented with $n$ value queries). Otherwise it samples a statistics group $N_{\mathrm{stat}}$, each bidder independently with probability $1/2$, runs the $2$-approximation algorithm of Lehmann, Lehmann and Nisan (as cited by the source) on $N_{\mathrm{stat}}$ to obtain a welfare estimate $\mathrm{ALG}_{\mathrm{stat}}$, sets $\psi_{\min} = \mathrm{ALG}_{\mathrm{stat}}/m^2$ and $\psi_{\max} = 8\,\mathrm{ALG}_{\mathrm{stat}}$, allocates nothing to $N_{\mathrm{stat}}$, and runs PriceLearningMechanism on the remaining bidders. PriceLearningMechanism uses parameters $\alpha = \Theta(1)$, $\beta = O(\log\log m)$ and $\gamma = \Theta(\alpha\beta)$: it partitions bidders at random into groups, and in each of $\beta$ iterations runs fixed-price auctions on one group at prices learned from earlier groups, refining a tree of candidate price levels; each bidder takes part in at most $\alpha$ auctions whose prices do not depend on its own reports.

Truthfulness: in a fixed-price auction a bidder takes a demanded bundle at prices it cannot influence, and the coin tosses that decide which of a bidder's auctions count are independent of its answers. The welfare analysis rests on the fixed-price auction lemma (Lemma 2.1): if $O$ is an allocation with supporting prices $q$ and $\delta < 1/2$, a fixed-price auction at prices $p$ earns at least $\delta \cdot q(M^*)$, where $M^*$ is the set of items with $\delta q_j \le p_j < q_j/2$. Supporting prices appear only in the analysis; the mechanism never queries clauses, so no XOS oracle is needed.

The restriction $m \ge m_0$ only keeps $\log\log m$ positive. For any $m$, the grand-bundle branch alone gives expected welfare at least $\frac12 \max_i v_i(M) \ge \mathrm{OPT}/(2m)$, because an optimal allocation has at most $m$ nonempty bundles and valuations are monotone; hence the bound $\mathbb E[\mathrm{val}(A)] \ge \mathrm{OPT}/(C' \max\{1, (\log\log m)^3\})$ holds for all $m \ge 1$ with a larger absolute constant $C'$.

Key unstated prerequisites needed before this node is ready for formalization:

- Normalized monotone XOS valuations, their clauses and supporting prices, and value and demand query access.
- Universal truthfulness of distributions over deterministic truthful mechanisms, and truthfulness of fixed-price auctions and of the grand-bundle second-price auction.
- The fixed-price auction lemma for allocations with supporting prices.
- The price-tree construction and the induction over iterations bounding the expected welfare of PriceLearningMechanism, with the removal of the price-range assumption.

## Depends on

- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)
- [Value Query](../combinatorial-auctions/value-query.md)

## Proof depends on

- [XOS valuations](../combinatorial-auctions/is-xos-2.md)
- [Universally truthful and truthful-in-expectation randomized mechanisms](../dsic-characterizations/universally-truthful-and-truthful-in-expectation-randomized-mechanisms.md)
- [Demand Query](../combinatorial-auctions/demand-query.md)
- [Value Query](../combinatorial-auctions/value-query.md)
- [Normalized monotone valuations with diminishing marginal values are XOS](../combinatorial-auctions/is-xos-of-diminishing-marginal.md)
- [Dobzinski: breaking the logarithmic barrier for truthful combinatorial auctions](dobzinski-breaking-the-logarithmic-barrier.md)

## Sources

- Sepehr Assadi and Sahil Singla, "Improved Truthful Mechanisms for Combinatorial Auctions with Submodular Bidders", *2019 IEEE 60th Annual Symposium on Foundations of Computer Science (FOCS 2019)*, 2019, 233–248, [https://doi.org/10.1109/FOCS.2019.00024](https://doi.org/10.1109/FOCS.2019.00024) (main theorems).
- Sepehr Assadi and Sahil Singla, "Improved Truthful Mechanisms for Combinatorial Auctions with Submodular Bidders", [arXiv:1911.02716v1](https://arxiv.org/abs/1911.02716v1) (Section 2.1 for valuations and queries; Lemma 2.1; Theorem 1 with Assumption 1 and Theorem 2 in Sections 1 and 3–5; Definition A.1; numbering of this version).
