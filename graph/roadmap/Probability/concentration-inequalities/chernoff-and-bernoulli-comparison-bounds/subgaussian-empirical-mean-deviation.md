# Sub-Gaussian empirical-mean deviation and its square exponential moment

Let $\mu$ be a [probability measure](../../foundations/probability-measures/is-probability-measure.md), $m \ge 1$, $D$ a
probability measure on a measurable space $A$, and $S_1, \dots, S_m$
[independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
random variables with values in $A$, each of law $D$. Let $f$ be a measurable function on $A$ with values in $[0, 1]$,
and $\Delta = \mathbb{E}_D[f] - (f(S_1) + \dots + f(S_m))/m$. Then $\Delta$ has a
[sub-Gaussian moment-generating function](../sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
with parameter $1/(4m)$, and $e^{2(m-1)\Delta^2}$ is integrable with expectation at most $\sqrt{m}$.

## Remarks

The variables $S_1, \dots, S_m$ are i.i.d. samples from $D$. At $m = 1$ the exponential $e^{2(m-1)\Delta^2}$ is
identically one.

In the PAC-Bayes analysis of Shalev-Shwartz and Ben-David, for a loss $\ell(h, \cdot)$ with values in $[0, 1]$, the
difference $\Delta(h) = L_D(h) - L_S(h)$ of the true and empirical risks of a hypothesis $h$ is $\Delta$ for
$f = \ell(h, \cdot)$, and the proof of their Theorem 31.1 bounds $\mathbb{E}\big[e^{2(m-1)\Delta(h)^2}\big]$ by $m$; the
bound $\sqrt{m}$ is at most $m$, and smaller for $m \ge 2$.

## Proof sketch

By Hoeffding's lemma, each centred summand $f(S_i)/m - \mathbb{E}_D[f]/m$, which takes values in an interval of length
$1/m$, has a sub-Gaussian moment-generating function with parameter $1/(4m^2)$, and independence adds the parameters,
which gives $1/(4m)$ for $-\Delta$ and so for $\Delta$. The
[exponential moment of the square of a sub-Gaussian variable](subgaussian-square-exponential-moment.md) with
$s = 2(m-1)$ and $c = 1/(4m)$ then gives $1/\sqrt{1 - (m-1)/m} = \sqrt{m}$.

## Sources

- W. Hoeffding, "Probability Inequalities for Sums of Bounded Random Variables", Journal of the American Statistical
  Association 58(301) (1963), 13–30: the bound on the moment-generating function of a bounded variable (Hoeffding's
  lemma).
- S. Shalev-Shwartz and S. Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge
  University Press, 2014: Hoeffding's lemma, Lemma B.7 (p. 426); Theorem 31.1 and its proof (pp. 416–417), with the
  deviation $\Delta(h)$ and the bound by $m$.
