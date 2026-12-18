# Rissanen lower bound on universal coding redundancy

For a smooth k-parameter family of sources, every code has expected redundancy at least about (k/2) log n except on a parameter set whose measure vanishes as n grows, and two-part codes achieve this rate.

**Theorem (Rissanen, 1984).** Let $k \ge 1$, let $\Theta \subseteq \mathbb{R}^k$ be open, and let $\{P_\theta : \theta \in \Theta\}$ be a family of processes on a finite alphabet for which there is an estimator $\hat\theta_n(X_1^n)$ such that $\sqrt{n}(\hat\theta_n - \theta)$ is bounded in $P_\theta$-probability uniformly over $\theta$ in every compact subset of $\Theta$. For a sequence of prefix codes with length functions $L_n$ on $\mathcal{A}^n$, let $R_n(\theta) = E_\theta L_n(X_1^n) - H_\theta(X_1^n)$, with logarithms base $2$. Fix a compact set $K \subset \Theta$ and $\varepsilon > 0$. Then for every $n$ there is a Borel set $A_n(\varepsilon) \subseteq K$ such that

$$
R_n(\theta) \ge (1 - \varepsilon)\, \frac{k}{2} \log_2 n \qquad \text{for all } \theta \in K \setminus A_n(\varepsilon),
$$

and the Lebesgue measure of $A_n(\varepsilon)$ tends to $0$ as $n \to \infty$; the exceptional sets may vary with $n$. Conversely, for the family of i.i.d. sources on an alphabet of size $k + 1$ parametrized by the interior of the probability simplex, two-part codes achieve $R_n(\theta) \le \frac{k}{2}\log_2 n + O(1)$ uniformly over $\theta$ in every compact subset of the interior.

## Expansion

The converse compares the code distribution $Q_n = 2^{-L_n}$ with the family on a grid of parameters in $K$ spaced about $n^{-1/2}$ apart; root-$n$ consistency of the estimator makes the laws at distinct grid points nearly disjoint. If the redundancy were below $(1 - \varepsilon)\frac{k}{2}\log_2 n$ on a set of grid points of non-vanishing proportion, $Q_n$ would assign too much total probability to their disjoint typical sets, contradicting Kraft's inequality; this bounds the measure of the exceptional set at each $n$. The finite-$n$ formulation does not by itself give a $\liminf$ statement for fixed $\theta$. The achievability describes $\hat\theta_n$ quantized to precision $n^{-1/2}$ with $\frac{k}{2}\log_2 n + O(1)$ bits and then the data with the corresponding distribution, whose excess codelength is bounded uniformly on compact subsets of the interior.

Key unstated prerequisites needed before this node is ready for formalization:

- Expected redundancy of prefix codes relative to a parametric family, and Kraft's inequality.
- Root-$n$ consistent estimators and the near-disjointness of laws at parameters spaced $n^{-1/2}$ apart.
- Two-part codes with quantized parameter estimates for the i.i.d. family.

## Depends on

- [Kraft's inequality for prefix codes](../../kraft-mcmillan-lengths.md)
- [Shannon source coding lower bound](../../shannon-s-source-coding-theorem/shannon-source-coding-lower-bound.md)

## Proof depends on

- [Kraft's inequality for prefix codes](../../kraft-mcmillan-lengths.md)
- [Shannon source coding lower bound](../../shannon-s-source-coding-theorem/shannon-source-coding-lower-bound.md)
- [Minimum description length bound with description length in nats](../../../../ComputerScience/machine-learning/generalization-bounds-and-concentration/occam-and-description-length-bounds/mdl-bound-with-length-in-nats.md)

## Sources

- J. Rissanen, "Universal coding, information, prediction, and estimation", *IEEE Transactions on Information Theory* 30(4) (1984), 629–636, [doi:10.1109/TIT.1984.1056936](https://doi.org/10.1109/TIT.1984.1056936) (Theorem 1, the redundancy lower bound outside sets of vanishing measure, and the achievability by two-part codes).
