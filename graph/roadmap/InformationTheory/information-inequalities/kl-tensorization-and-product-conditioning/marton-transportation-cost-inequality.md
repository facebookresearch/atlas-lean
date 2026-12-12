# Marton transportation-cost inequality

For product measures on finite product spaces, the normalized Hamming transportation distance to any other measure is at most the square root of the relative entropy divided by 2n, which yields measure concentration and the blowing-up lemma.

**Theorem (Marton, 1986 and 1996).** Let $n \ge 1$, let $\mathcal{X}$ be a finite set, let $P = P_1 \otimes \cdots \otimes P_n$ be a product probability measure on $\mathcal{X}^n$, and let $Q$ be any probability measure on $\mathcal{X}^n$. Define the normalized Hamming transportation cost

$$
\bar d(Q, P) = \min_{\pi} E_{\pi}\Bigl[\frac1n \sum_{i=1}^{n} \mathbb{1}[X_i \ne Y_i]\Bigr],
$$

the minimum (attained, since the set of couplings is compact) over couplings $\pi$ of $Q$ (law of $X$) and $P$ (law of $Y$). Then

$$
\bar d(Q, P) \le \sqrt{\frac{D(Q \,\|\, P)}{2n}},
$$

with $D$ in nats and $D(Q \,\|\, P) = +\infty$ (making the bound trivial) when $Q$ is not absolutely continuous with respect to $P$.

## Expansion

For $n = 1$ the inequality is Pinsker's inequality, since the optimal coupling of two laws on a finite set achieves their total variation distance. Tensorization: build a coupling coordinate by coordinate, coupling the conditional law $Q(x_i \mid x^{i-1})$ with $P_i$ optimally for each value of $x^{i-1}$, so the expected number of disagreements is at most $\sum_i E\sqrt{D(Q_{i \mid X^{i-1}} \| P_i)/2}$; Cauchy–Schwarz and the chain rule for relative entropy give the bound. The 1996 paper also treats contracting Markov chains, with constants depending on the contraction coefficient; that extension is not part of the statement above.

Key unstated prerequisites needed before this node is ready for formalization:

- Couplings and the Hamming (Ornstein $\bar d$) transportation distance.
- Pinsker's inequality and the chain rule for relative entropy.

## Depends on

- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Pinsker's inequality, square-root form](../total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md)

## Proof depends on

- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Pinsker's inequality, square-root form](../total-variation-and-pinsker-s-inequality/total-variation-dist-le-sqrt-kl-div.md)
- [Tensorization of KL divergence and product Pinsker bounds](kl-tensorization-for-products.md)

## Sources

- K. Marton, "A simple proof of the blowing-up lemma", *IEEE Transactions on Information Theory* 32(3) (1986), 445–446, [doi:10.1109/TIT.1986.1057176](https://doi.org/10.1109/TIT.1986.1057176) (main inequality).
- K. Marton, "Bounding $\bar d$-distance by informational divergence: a method to prove measure concentration", *The Annals of Probability* 24(2) (1996), 857–866, [doi:10.1214/aop/1039639365](https://doi.org/10.1214/aop/1039639365) (main theorems).
