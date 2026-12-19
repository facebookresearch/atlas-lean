# Shannon entropy lower bound from statistical distance to uniform

Let $n$ be a natural number, let $p$ be a probability mass function on the set $\{0,1\}^n$ of
$n$-bit strings, and let $U_n$ be the uniform distribution on $\{0,1\}^n$. Let $\delta$ be the
[total variation distance](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
of $p$ and $U_n$: the supremum, over all sets $B \subseteq \{0,1\}^n$, of $|p(B) - U_n(B)|$. Let
$H(p) = -\sum_{x} p(x) \log_2 p(x)$ be the [Shannon entropy](../shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
of $p$ in bits, where a term with $p(x) = 0$ contributes $0$. Then

$$
H(p) \ge (n - 1)(1 - 2\delta)
$$

for every natural number $n$, including $n = 0$, where $\{0,1\}^0$ consists of the empty string
alone. If moreover $n \ge 1$ and $\delta \le 1/n^2$, then

$$
H(p) \ge n - 2.
$$

Both subtractions are taken in the real numbers, not truncated at $0$.

## Remarks

Other pages give the half-sum form of $\delta$: by
[Total variation norm is twice the supremum over events](../../information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
and [Total variation norm of discrete laws is the l1 distance of their masses](../../../Probability/convergence-of-measures/distances-between-probability-measures/tv-dist-to-measure-eq-tsum-abs-sub.md),
$\delta = \frac{1}{2} \sum_{x} |p(x) - 2^{-n}|$, half the sum of the absolute differences of the
atom masses. This half sum is the statistical distance that Liu and Pass use (arXiv:2009.11514v1,
Section 2.5, p. 9).

## Sources

- Y. Liu and R. Pass, "On One-way Functions and Kolmogorov Complexity", arXiv:2009.11514v1, 2020, Section 2.5, Lemma 2.2 and its proof (p. 9): the bound $H(p) \ge n - 2$ for every $n \ge 4$ when $\delta \le 1/n^2$, with the statistical distance defined as half the sum of the absolute differences of the masses.
- Y. Liu and R. Pass, "On One-way Functions and Kolmogorov Complexity", 2020 IEEE 61st Annual Symposium on Foundations of Computer Science (FOCS), pp. 1243–1254, §II-E, Lemma 2 (p. 1248) (not read; unverified): the same bound for $n \ge 4$.
- The bound $(n - 1)(1 - 2\delta)$ for every $n$, and the bound $n - 2$ for $n = 1, 2, 3$: proved by the linked declaration, by the event form of the total variation distance.
