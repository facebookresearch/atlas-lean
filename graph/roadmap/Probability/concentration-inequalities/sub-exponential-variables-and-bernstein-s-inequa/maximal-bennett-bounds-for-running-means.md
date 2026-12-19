# Maximal Bennett bounds for running sums of variables bounded above

Let $U$ be a real random variable on a probability space with $\mathbb{E}[U^2] < \infty$ and $U \le b''$ almost surely
for some real $b''$. Write $\mu = \mathbb{E}[U]$, $b' = b'' - \mu$ (so $b' \ge 0$), $b''_+ = \max(b'', 0)$ and
$\operatorname{Var} U = \mathbb{E}[(U - \mu)^2]$. Let $n \ge 1$ and let $U_1, \dots, U_n$ be independent random variables,
each with the same law as $U$, with running means $\bar U_t = \frac1t \sum_{s=1}^t U_s$ for $1 \le t \le n$. Then for
every $x > 0$:

1. with probability at least $1 - e^{-x}$, simultaneously for every $t \in \{1, \dots, n\}$,

    $$
    t\big(\bar U_t - \mu\big) \le \sqrt{2 n \mathbb{E}[U^2]\, x} + \frac{b''_+ x}{3};
    $$

2. with probability at least $1 - e^{-x}$, simultaneously for every $t \in \{1, \dots, n\}$,

    $$
    t\big(\bar U_t - \mu\big) \le \sqrt{2 n \operatorname{Var}(U)\, x} + \frac{b' x}{3}.
    $$

Here $t(\bar U_t - \mu) = \sum_{s=1}^t (U_s - \mu)$. When $b' = 0$, $U = \mu$ almost surely, and both sides of the
second bound are $0$. The source states the result for every $U$ bounded above whose mean exists; this page assumes
$\mathbb{E}[U^2] < \infty$, without which both right-hand sides are infinite.

## Remarks

The source's claims beyond the statement above. Bernstein's inequality in its usual form, turned into a confidence
bound, controls only the single time $t = n$, and with second term $2b'x/3$ instead of $b'x/3$; the second bound
above improves on it in both respects (Remark 3, p. 35). The source proves the second bound with Freedman's maximal
tail bound for martingales, and the first with the same martingale argument, started from the one-step bound
$\mathbb{E}\big[e^{\lambda(U - \mu) - \lambda^2 g(\lambda b'')\mathbb{E}[U^2]}\big] \le 1$ for $\lambda > 0$, where
$g(r) = (e^r - 1 - r)/r^2$ for $r \ne 0$ (proof of Lemma 5, pp. 34–35). The source writes only this quotient; this
page sets $g(0) = 1/2$, its continuous extension, which the one-step bound needs when $b'' = 0$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Bennett's one-step moment generating function bound](../adaptive-martingale-tail-bounds/bennett-one-step-mgf-bound.md)
- [Ville's maximal inequality](../../hypothesis-testing/sequential-tests-and-quickest-change-detection/anytime-valid-confidence-sequences/ville/ville-maximal-ineq.md)

## Sources

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19) (2009), 1876–1902; authors' copy, whose numbering and pages are used here: <https://sites.ualberta.ca/~szepesva/papers/ucbtuned-journal.pdf>. Lemma 5 (Section A.3, p. 34), its proof (pp. 34–35) and Remark 3 (p. 35).
- D. A. Freedman, "On tail probabilities for martingales", *The Annals of Probability* 3(1) (1975), 100–118, Result (1.6) (not read; unverified), which the proof of Lemma 5 in the first source applies.
- J.-Y. Audibert, *PAC-Bayesian statistical learning theory*, PhD thesis, Universités Paris 6 and Paris 7 (2004), Chapter 2, Inequality (8.2) and Remark 8.1 (not read; unverified), which the first source cites for the one-step bound in the Remarks.
