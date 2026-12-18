# Chernoff optimal exponent for Bayesian hypothesis testing

In Bayesian testing between two distributions from n i.i.d. observations, the minimum error probability decays exponentially with exponent equal to the Chernoff information, regardless of the positive prior probabilities.

**Theorem (Chernoff, 1952).** Let $P_0 \ne P_1$ be probability distributions on a finite set $\mathcal{X}$, and let $\pi_0, \pi_1 > 0$ with $\pi_0 + \pi_1 = 1$. For $n \ge 1$ let $P_e^{(n)}$ be the minimum, over tests $\phi_n : \mathcal{X}^n \to \{0, 1\}$, of the Bayesian error probability $\pi_0 P_0^{\otimes n}(\phi_n = 1) + \pi_1 P_1^{\otimes n}(\phi_n = 0)$. For $0 < \lambda < 1$ let $G(\lambda) = \sum_{x \in \mathcal{X}} P_0(x)^{\lambda} P_1(x)^{1 - \lambda}$, with $0^{\lambda} = 0$ (so only $x$ in both supports contribute), and define the Chernoff information

$$
C(P_0, P_1) = -\log \inf_{0 < \lambda < 1} G(\lambda) \in (0, +\infty],
$$

with $-\log 0 = +\infty$. Then, with the same logarithm base on both sides and $-\log 0 = +\infty$,

$$
\lim_{n \to \infty} -\frac1n \log P_e^{(n)} = C(P_0, P_1).
$$

In particular, if $P_0$ and $P_1$ have disjoint supports, then $P_e^{(n)} = 0$ for all $n \ge 1$ and $C(P_0, P_1) = +\infty$. The limit does not depend on $\pi_0, \pi_1$, and it is attained by the likelihood ratio test.

## Expansion

The optimal Bayesian test is the likelihood ratio test, and its error is $\sum_{x^n} \min(\pi_0 P_0^{\otimes n}(x^n), \pi_1 P_1^{\otimes n}(x^n))$. The upper bound uses $\min(a, b) \le a^{\lambda} b^{1 - \lambda}$ for $0 < \lambda < 1$ and the product structure, giving $P_e^{(n)} \le G(\lambda)^n$ for every such $\lambda$. For the lower bound, $\log G$ is convex on $(0, 1)$. If its infimum is attained at an interior point $\lambda^*$, the tilted law proportional to $P_0^{\lambda^*} P_1^{1 - \lambda^*}$ makes both error terms of exponent $C(P_0, P_1)$, by Cramér's theorem or the method of types applied to the log-likelihood ratio. If the infimum is approached as $\lambda \to 1$ (respectively $\lambda \to 0$), it equals $P_0(\operatorname{supp} P_1)$ (respectively $P_1(\operatorname{supp} P_0)$), and the error term of the corresponding hypothesis on the event that all observations lie in the common support gives the matching lower bound.

Key unstated prerequisites needed before this node is ready for formalization:

- The likelihood ratio test and the Bayesian error formula.
- Convexity of $\log G$ on $(0, 1)$ and its boundary limits in terms of supports.
- Cramér's theorem or the method of types for the log-likelihood ratio under a tilted law.

## Depends on

- [Classical Helstrom identity](helstrom-max-sum.md)
- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Classical Helstrom identity](helstrom-max-sum.md)
- [Relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Sanov's theorem for finite alphabets](../../entropy-and-mutual-information/method-of-types/sanov-theorem-for-finite-alphabets.md)
- [Type class](../../entropy-and-mutual-information/method-of-types/type-class.md)

## Sources

- H. Chernoff, "A measure of asymptotic efficiency for tests of a hypothesis based on the sum of observations", *The Annals of Mathematical Statistics* 23(4) (1952), 493–507, [doi:10.1214/aoms/1177729330](https://doi.org/10.1214/aoms/1177729330) (main theorem).
