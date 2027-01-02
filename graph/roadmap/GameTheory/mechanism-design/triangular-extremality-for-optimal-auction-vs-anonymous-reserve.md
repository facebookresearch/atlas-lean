# Triangular extremality for the optimal auction versus the anonymous reserve

For a single item sold to bidders with independent values drawn from regular distributions, let $\mathrm{OPT}$ be the supremum of expected revenue over incentive-compatible, individually rational mechanisms and $\mathrm{AR}$ the supremum, over anonymous reserves $r \ge 0$, of the expected revenue of the second-price auction with reserve $r$. A triangular distribution $\mathrm{TRI}(v, q)$, with $v > 0$ and $0 < q \le 1$, has cumulative distribution function $\frac{(1-q)x}{(1-q)x + vq}$ for $0 \le x < v$ and $1$ for $x \ge v$: an atom of mass $q$ at $v$ above a continuous part, with a triangular revenue curve. Jin, Lu, Tang and Xiao also count as triangular the limit $\mathrm{TRI}(\infty)$ of $\mathrm{TRI}(N, 1/N)$ as $N \to \infty$, whose distribution function is $x/(x+1)$, and both instances of their Theorem 3 use it. The paper defines the revenue gap between two mechanisms as "the largest ratio between revenues from a pair of mechanisms", here $\mathrm{OPT}/\mathrm{AR}$ over independent regular distributions, and in its Remark 4 conjectures that "the worst case of the Myerson Auction vs. Anonymous Reserve problem is reached by a triangular instance". Is the worst case of $\mathrm{OPT}/\mathrm{AR}$ over independent regular distributions reached by a triangular instance, in the sense of Remark 4?

## What would settle it

Remark 4 does not say whether "reached" means attained by one instance or approached by a sequence of them, nor how many buyers the instance has; in §1.1 the same paper conjectures that "the tight ratio is reached by an instance with infinite number of buyers", without defining the revenue of such an instance. A resolution must fix a reading and say which it settles.

One precise reading, an interpretation adopted on this page and not one that Remark 4 expressly stipulates, is finite attainment: is there an instance of finitely many independent triangular distributions, $\mathrm{TRI}(\infty)$ allowed, whose ratio $\mathrm{OPT}/\mathrm{AR}$ equals the supremum of $\mathrm{OPT}/\mathrm{AR}$ over all instances of finitely many independent regular distributions with $0 < \mathrm{AR}$ and $\mathrm{OPT} < \infty$? It is settled positively by such an instance together with a proof that its ratio equals that supremum, and negatively by a proof that the ratio of every such triangular instance is strictly smaller than the supremum. Readings that allow infinitely many buyers or a limit of instances are different questions.

## A finite-parameter question from the course

[Unit 15](https://github.com/facebookresearch/atlas-lean/blob/39b2cb182adcf1c5f253e84d84aeba3eea208fdd/docs/teaching/simple-versus-optimal-mechanisms/unit-15-frontier-triangular-extremality.md#the-question) of the graduate course on simple versus optimal mechanisms asks a different question, which neither paper states and which differs from the finite-attainment reading above. Let $\mathcal{R}$ be the set of finite independent instances of regular distributions with $0 < \mathrm{AR} < \infty$ and $\mathrm{OPT} < \infty$, and $\mathcal{T} \subseteq \mathcal{R}$ the instances in which every distribution is $\mathrm{TRI}(v, q)$ with $0 < v < \infty$ and $0 < q \le 1$, so that $\mathrm{TRI}(\infty)$ is excluded. Is $\sup_{\mathcal{T}} \mathrm{OPT}/\mathrm{AR} = \sup_{\mathcal{R}} \mathrm{OPT}/\mathrm{AR}$? This compares suprema and asks nothing about attainment. A reduction that turns every instance of $\mathcal{R}$ into instances of $\mathcal{T}$ whose ratios come arbitrarily close to its own would settle it positively. An instance of $\mathcal{R}$ whose ratio is strictly greater than $\sup_{\mathcal{T}} \mathrm{OPT}/\mathrm{AR}$, for example greater than a proved upper bound on it, would settle it negatively; exceeding the ratio of each instance of $\mathcal{T}$ is not enough, as that supremum need not be attained.

## Status

Jin, Lu, Tang and Xiao pose the conjecture of Remark 4 in the version cited, and Unit 15 poses the finite-parameter question; this page does not certify the present status of either. The supporting open-problem statement is older or its status evidence is incomplete; check later literature before relying on it.

Remark 4 grounds the conjecture on Lemma 1 of the same paper: on triangular instances, sequential posted pricing earns exactly the optimal revenue. Theorem 3 gives a three-buyer and a four-buyer triangular instance, both including $\mathrm{TRI}(\infty)$, for which the paper reports $\mathrm{AR} = 1$ and $\mathrm{OPT} \approx 2.1361$, and $\mathrm{AR} \approx 1.0000$ and $\mathrm{OPT} \approx 2.1596$, computing the four-buyer values numerically; Table 2 lists the ratio of the optimal auction to the anonymous reserve for asymmetric regular distributions as $[2.1596, C^*]$. Jin, Lu, Qi, Tang and Xiao prove the upper bound $C^* \approx 2.62$ on that ratio and record that whether it is tight remains unknown.

This page records the cited research question and asserts no theorem or present-status certification.

## Depends on

- [Finite-parameter triangular law with given top value and top probability](single-parameter-auctions/is-finite-triangular-law-with.md)
- [The limiting triangular law TRI(∞)](simple-versus-optimal-mechanisms/concrete-regular-laws/equal-revenue-law.md)
- [Finite triangular laws converge to the limiting triangular law](limiting-triangular-distribution.md)
- [The second-price auction with anonymous reserve `ρ`](single-parameter-auctions/anonymous-reserve.md)
- [The statement that the finite triangular and regular OPT/AR suprema are equal](optimal-auctions-and-virtual-valuations/triangular-arextremality-conjecture.md)

## Proof depends on

- [The support-admissible optimum is posting the tops in descending order](single-parameter-auctions/is-greatest-finite-triangular-support-op.md)
- [The sequential posted-price benchmark is posting the tops in descending order](single-parameter-auctions/sequential-posted-price-benchmark-finite.md)
- [Revenue of posting the tops in index order](single-parameter-auctions/sequential-posted-price-revenue-finite-t-2.md)
- [Revenue at a fixed anonymous reserve](anonymous-reserve-tail-formula.md)

## Expansion

For finite-parameter triangular instances, posting the top values in descending order gives the numerator: it is optimal [among support-admissible mechanisms](single-parameter-auctions/is-greatest-finite-triangular-support-op.md), whose signed payments satisfy the integrability conditions stated there, it attains the [sequential posted-price benchmark](single-parameter-auctions/sequential-posted-price-benchmark-finite.md), and its revenue has a [closed formula](single-parameter-auctions/sequential-posted-price-revenue-finite-t-2.md). The [fixed-reserve identity](anonymous-reserve-tail-formula.md) gives the revenue at a specified reserve when there are at least two buyers. None of these pages optimizes the reserve over triangular instances or accounts for the contribution of the limiting buyer to optimal revenue. Separate supporting results are the candidate-reserve reduction of Lemma 9, the three- and four-buyer calculations of Theorem 3 (both including the limiting law, with the four-buyer calculation numerical), and the general upper bound $C^*$ from the anonymous-pricing comparison. Those bounds do not establish the exact supremum.

The finite-attainment reading requires either a finite triangular instance, allowing the limiting law, that matches the regular-instance supremum or a proof that every such instance falls strictly below it. An infinite-buyer reading requires a definition of the relevant revenues; a reading based on a sequence of instances does not by itself imply attainment. The distinct finite-parameter question excludes the limiting law and compares suprema. A positive answer can follow from a ratio-preserving approximation by finite-parameter triangular instances; a negative answer requires a regular-instance ratio strictly above their supremum, not merely above each of their individual ratios.

## Sources

- Yaonan Jin, Pinyan Lu, Zhihao Gavin Tang and Tao Xiao, *Tight Revenue Gaps among Simple Mechanisms*, SIAM Journal on Computing, doi:10.1137/19M126178X; author version arXiv:1804.00480v2 (2020), §1.1, §2.1, Lemma 1, Theorem 3 and Remark 4 (§5), and Table 2 (§6). <https://arxiv.org/abs/1804.00480v2>
- Yaonan Jin, Pinyan Lu, Qi Qi, Zhihao Gavin Tang and Tao Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proceedings of the 51st ACM Symposium on Theory of Computing (2019), 674–685, doi:10.1145/3313276.3316331; author version arXiv:1811.00763v1, §1. <https://arxiv.org/abs/1811.00763v1>
- *Simple vs. Optimal Mechanisms*, graduate course in this repository, Unit 15, "The question". <https://github.com/facebookresearch/atlas-lean/blob/39b2cb182adcf1c5f253e84d84aeba3eea208fdd/docs/teaching/simple-versus-optimal-mechanisms/unit-15-frontier-triangular-extremality.md#the-question>
