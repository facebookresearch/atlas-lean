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

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Expansion

A good expansion links pages for the two results the source's proof (Section A.3, pp. 34–37) rests on:

- Freedman's tail bound for martingales, Result (1.6) of D. A. Freedman, "On tail probabilities for martingales",
  *The Annals of Probability* 3(1) (1975), 100–118 (not read; unverified), which the source applies in the proof of its Lemma 5
  (p. 34) to sums of independent variables bounded above, with any law. The graph's
  [Freedman's maximal inequality for adaptive supermartingales](../adaptive-martingale-tail-bounds/freedman-maximal-inequality.md)
  covers processes whose steps have discrete laws only;
- the source's Lemma 5 (Section A.3, pp. 34–35): for independent copies $U_1, \dots, U_n$ of a variable bounded
  above, two Bennett-type bounds on $t(\bar U_t - \mathbb{E} U)$ that hold simultaneously for $1 \le t \le n$ with
  probability at least $1 - e^{-x}$, one with the variance, from Freedman's result, and one with the second moment, from
  a change in the supermartingale behind it (p. 35).

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; the version read is the authors' copy, whose numbering and pages are used here, <https://imagine.enpc.fr/publications/papers/TCS08.pdf>: Theorem 1 (pp. 8–9), with $0 \in \mathbb{N}$ (p. 6) and the rewards in $[0, b]$ for some $b > 0$ (Section 3, p. 7), and its proof, Lemma 5 and Section A.3 (pp. 34–37).
