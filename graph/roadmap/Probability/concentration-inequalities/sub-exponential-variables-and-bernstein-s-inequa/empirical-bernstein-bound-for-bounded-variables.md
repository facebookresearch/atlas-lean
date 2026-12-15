# Empirical Bernstein bound for bounded variables

Let $b > 0$ and let $X_1, X_2, \dots$ be i.i.d. random variables taking their values in $[0, b]$, with common expected
value $\mu = \mathbb{E}[X_1]$. For an integer $t \ge 1$ let

$$
\bar X_t = \frac1t \sum_{i=1}^t X_i \qquad\text{and}\qquad V_t = \frac1t \sum_{i=1}^t \big(X_i - \bar X_t\big)^2
$$

be the empirical mean and the empirical variance of $X_1, \dots, X_t$. Then:

1. for every integer $t \ge 1$ and every $x > 0$, with probability at least $1 - 3e^{-x}$,

    $$
    \big|\bar X_t - \mu\big| \le \sqrt{\frac{2 V_t x}{t}} + \frac{3 b x}{t};
    $$

2. with

    $$
    \beta(x, t) = 3 \inf_{1 < \alpha \le 3} \Big(\frac{\log t}{\log \alpha} \wedge t\Big) e^{-x/\alpha},
    $$

    where $u \wedge v$ is the minimum of $u$ and $v$, for every integer $t \ge 3$ and every $x > 0$, with probability at
    least $1 - \beta(x, t)$ the inequality

    $$
    \big|\bar X_s - \mu\big| \le \sqrt{\frac{2 V_s x}{s}} + \frac{3 b x}{s}
    $$

    holds simultaneously for $s \in \{1, 2, \dots, t\}$.

The source states both parts for every $t \in \mathbb{N}$, the natural numbers including zero. This page states the
first part for $t \ge 1$ and the second for $t \ge 3$, the range its proof covers (Section A.3, pp. 36–37): at $t = 0$
the empirical mean and variance divide by zero, and at $t = 1$, $\beta(x, 1) = 0$, so the second part would assert
$|X_1 - \mu| \le 3 b x$ almost surely.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None. The proof needs an external prerequisite, as cited by the source: Freedman's inequality for martingales
(D. A. Freedman, "On tail probabilities for martingales", *The Annals of Probability* 3(1) (1975), 100–118,
Result (1.6)), from which the source derives a Bennett-type bound uniform over the times $1 \le t \le n$ (its Lemma 5,
p. 34).

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; the version read is the authors' copy, whose numbering and pages are used here, <https://imagine.enpc.fr/publications/papers/TCS08.pdf>: Theorem 1 (pp. 8–9), with the set $\mathbb{N}$ of natural numbers including zero (p. 6) and the rewards in $[0, b]$ for some $b > 0$ (Section 3, p. 7), and its proof, Lemma 5 and Section A.3 (pp. 34–37).
