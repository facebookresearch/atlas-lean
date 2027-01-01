# Empirical Bernstein bound for bounded variables

Let $b > 0$ and let $X_1, X_2, \dots$ be independent, identically distributed real random variables with values in $[0, b]$, with common expected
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

    where $u \wedge v = \min(u, v)$, for every integer $t \ge 3$ and every $x > 0$, with probability at
    least $1 - \beta(x, t)$ the inequality

    $$
    \big|\bar X_s - \mu\big| \le \sqrt{\frac{2 V_s x}{s}} + \frac{3 b x}{s}
    $$

    holds simultaneously for $s \in \{1, 2, \dots, t\}$.

The source states both parts for every $t \in \mathbb{N}$, where $\mathbb{N}$ contains $0$. This page states the
first part for $t \ge 1$ and the second for $t \ge 3$ (Section A.3, pp. 36–37).

## Remarks

The source's claims beyond the statement above. To prove the first part, the source proves the slightly stronger
bound of [Empirical Bernstein bound uniform over a fixed horizon](empirical-bernstein-bound-uniform-over-a-horizon.md),
simultaneous over $1 \le t \le n$ for a fixed horizon $n$, and it derives the second part from that bound (Section A.3,
(47) and (51), pp. 36–37).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Empirical Bernstein bound uniform over a fixed horizon](empirical-bernstein-bound-uniform-over-a-horizon.md)

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; authors' copy, whose numbering and pages are used here: <https://sites.ualberta.ca/~szepesva/papers/ucbtuned-journal.pdf>. Theorem 1 (pp. 8–9), with $0 \in \mathbb{N}$ (p. 6) and the rewards in $[0, b]$ for some $b > 0$ (Section 3, p. 7), and its proof (Section A.3, pp. 36–37).
