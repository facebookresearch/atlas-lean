# Levin's coding theorem

Prefix-free Kolmogorov complexity equals minus the logarithm of the universal discrete semimeasure, up to an additive constant, linking program size to algorithmic probability.

**Theorem (Levin, 1974; Chaitin, 1975).** A partial computable $M : 2^{<\mathbb{N}} \rightharpoonup 2^{<\mathbb{N}}$ is *prefix-free* if its domain contains no two strings one of which is a proper prefix of the other; fix a universal prefix-free machine $U$ (for every prefix-free $M$ there is $\rho$ with $U(\rho p) = M(p)$ for all $p$) and let $K(\sigma) = \min\{|p| : U(p) = \sigma\}$ be prefix-free complexity. A *discrete semimeasure* is a function $m : 2^{<\mathbb{N}} \to [0, 1]$ with $\sum_\sigma m(\sigma) \le 1$, and it is *lower semicomputable* if $\{(\sigma, q) : q < m(\sigma)\}$ is c.e. There is a lower semicomputable discrete semimeasure $\mathbf{m}$ that is maximal up to a multiplicative constant (for every such $m$ there is $c > 0$ with $m \le c\,\mathbf{m}$), and for every such maximal $\mathbf{m}$ there is a constant $d$ with

$$
\bigl| K(\sigma) + \log_2 \mathbf{m}(\sigma) \bigr| \le d \quad \text{for all strings } \sigma.
$$

In particular $Q_U(\sigma) = \sum_{U(p) = \sigma} 2^{-|p|}$ satisfies $K(\sigma) = -\log_2 Q_U(\sigma) + O(1)$.

## Expansion

A maximal semimeasure is obtained by mixing an effective list of all lower semicomputable semimeasures with weights $2^{-e-1}$. The function $\sigma \mapsto 2^{-K(\sigma)}$ and $Q_U$ are lower semicomputable semimeasures by Kraft's inequality, so $2^{-K(\sigma)} \le Q_U(\sigma) \le c\,\mathbf{m}(\sigma)$. For the converse inequality, enumerate requests $(k+1, \sigma)$ whenever the approximation to $\mathbf{m}(\sigma)$ first exceeds $2^{-k}$; the total weight is at most $2\sum_\sigma \mathbf{m}(\sigma) \le 2$, and after halving, the Kraft–Chaitin theorem gives a prefix-free machine assigning $\sigma$ a description of length $-\log_2 \mathbf{m}(\sigma) + O(1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Lower semicomputable discrete semimeasures and their effective enumeration
- Kraft's inequality for prefix-free domains
- The Kraft–Chaitin bounded request theorem

## Depends on

- [Kolmogorov complexity](../k.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)

## Proof depends on

- [Kolmogorov complexity](../k.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Solomonoff's prior and the measure mixture](../computability-of-solomonoff-induction/solomonoff-s-prior-and-the-measure-mixture.md)
- [Optimality (the invariance theorem)](../exists-k-le-of-partrec.md)

## Sources

- G. J. Chaitin, "A theory of program size formally identical to information theory", *Journal of the ACM* 22 (1975), 329–340, [https://doi.org/10.1145/321892.321894](https://doi.org/10.1145/321892.321894) (the coding theorem relating program size and algorithmic probability).
- L. A. Levin, "Laws of information conservation (nongrowth) and aspects of the foundation of probability theory", *Problems of Information Transmission* 10 (1974), 206–210 (the coding theorem).
