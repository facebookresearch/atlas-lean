# Empirical Bernstein bound uniform over a fixed horizon

Let $b > 0$, let $n \ge 1$ and let $X_1, \dots, X_n$ be independent, identically distributed real random variables
with values in $[0, b]$, with common expected value $\mu = \mathbb{E}[X_1]$. For $1 \le t \le n$ let

$$
\bar X_t = \frac1t \sum_{i=1}^t X_i \qquad\text{and}\qquad V_t = \frac1t \sum_{i=1}^t \big(X_i - \bar X_t\big)^2
$$

be the empirical mean and the empirical variance of $X_1, \dots, X_t$. Then for every $x > 0$, with probability at
least $1 - 3e^{-x}$, simultaneously for every $t \in \{1, \dots, n\}$,

$$
\big|\bar X_t - \mu\big| < \frac{\sqrt{2 n V_t x}}{t} + \frac{3 b n x}{t^2}.
$$

The inequality is strict. The source writes $0 \le t \le n$, where its right-hand side divides by $0$ at $t = 0$;
this page states the bound for $1 \le t \le n$ (Section A.3, (47), p. 36).

## Remarks

The source's claims beyond the statement above. The source notes that this bound is slightly stronger than the first
part of [the empirical Bernstein bound for bounded variables](empirical-bernstein-bound-for-bounded-iid-variables.md),
and it proves that bound's time-uniform part from this one (Section A.3, pp. 36–37).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Maximal Bennett bounds for running sums of variables bounded above](maximal-bennett-bounds-for-running-means.md)

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; authors' copy, whose numbering and pages are used here: <https://sites.ualberta.ca/~szepesva/papers/ucbtuned-journal.pdf>. The bound (47) in the proof of Theorem 1 (Section A.3, p. 36), with the rewards in $[0, b]$ for some $b > 0$ (Section 3, p. 7), and its proof from Lemma 5 (p. 36).
