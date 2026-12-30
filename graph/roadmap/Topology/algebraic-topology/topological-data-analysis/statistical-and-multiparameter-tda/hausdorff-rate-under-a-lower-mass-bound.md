# Hausdorff rate for a sample under a lower mass bound

Let $P$ be a Borel probability measure on a metric space with compact support $M$ and $P(M)=1$. Suppose $a,b>0$ and $P(B(x,r))\ge\min(1,ar^b)$ for every $x\in M$ and $r>0$, using open balls. Let $S_n=\{X_1,\ldots,X_n\}$ for independent observations with law $P$. For $n\ge1$ and $\varepsilon>0$ the Hausdorff distance satisfies

$$\Pr\{d_H(M,S_n)>2\varepsilon\}\le\min\left(1,\frac{2^b}{a\varepsilon^b}\exp(-na\varepsilon^b)\right).$$

There are constants $C_1,C_2>0$ depending only on $a,b$ such that

$$\limsup_{n\to\infty}\left(\frac n{\log n}\right)^{1/b}d_H(M,S_n)\le C_1\quad\text{almost surely},$$

$$\lim_{n\to\infty}\Pr\left\{d_H(M,S_n)\le C_2\left(\frac{\log n}n\right)^{1/b}\right\}=1.$$

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md), for the support of a measure.
- [Open ball in a pseudometric space](../../../metric-spaces/metric-open-ball.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [The Hausdorff metric on nonempty compact sets](../../../metric-spaces/hausdorff-distance-between-sets/metric-on-nonempty-compacts.md)

## Proof depends on

- [Covering a support with a lower mass bound](covering-a-support-with-a-lower-mass-bound.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md)
- [Reciprocal real powers on the natural numbers](../../../../Analysis/sequences-and-series/convergence/convergence-tests/the-threshold-for-convergence-of-a-p-series/reciprocal-real-powers-on-the-natural-numbers.md)
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Sources

- F. Chazal, M. Glisse, C. Labruère, and B. Michel, [*Convergence rates for persistence diagram estimation in topological data analysis*](https://jmlr.org/papers/volume16/chazal15a/chazal15a.pdf), *Journal of Machine Learning Research* 16(110) (2015), §2.2, (2.1)–(2.2), pp. 3608–3609, Theorem 2, pp. 3613–3614, and Appendix B.1, pp. 3625–3626.
