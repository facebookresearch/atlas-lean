# Statistical certification of simulators by exact finite-sample tests

Let $A$ be an event whose probability $p_0$ under the exact model is known in closed form, and let $p$ be its probability under the simulator. For example, for $n=2$ lineages under [Kingman's coalescent](../../../Biology/coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/hudson-s-algorithm-without-recombination-samples.md) in coalescent time units, $P(T_{\mathrm{MRCA}}>t)=e^{-t}$ for $t\ge 0$.

For $B\in\mathbb N$, run $B$ independent replicates of the simulator. The number $X$ in which $A$ occurs has law $\mathrm{Bin}(B,p)$. Fix $0<\alpha<1$. Consider two rules for testing $p=p_0$: reject when the [central two-sided binomial p-value](central-two-sided-binomial-pvalue.md) is at most $\alpha$, or reject when $p_0$ lies outside the closed [Clopper–Pearson interval](clopper-pearson-coverage.md) of confidence level $1-\alpha$. For either rule:

- if the simulator is exact ($p=p_0$), the probability of rejection is at most $\alpha$, for every $B$;
- if $p\ne p_0$ is fixed, the probability of rejection tends to $1$ as $B\to\infty$.

For $c\ge 1$ events $A_1,\dots,A_c$, the probability of rejecting at least one true null (the familywise error rate) is at most $\alpha$ under the [Bonferroni procedure](../multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md) (each test at level $\alpha/c$) or under [Holm's procedure](../multiple-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md) applied to the central p-values.

For example, a simulator that returns a biased coin with probability $p\ne p_0$ of $A$ is rejected with probability tending to $1$.

## Depends on

- [Clopper–Pearson lower confidence limit](clopper-pearson-lower.md)
- [Clopper–Pearson upper confidence limit](clopper-pearson-upper.md)
- [Central two-sided p-value of the exact binomial test](central-two-sided-binomial-pvalue.md)
- [Binomial law as a probability measure](../../central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Bonferroni rejection set](../multiple-testing/bonferroni-correction/bonferroni-rejections.md)
- [Hypotheses rejected by Holm's step-down procedure](../multiple-testing/holm-bonferroni-method/holm-rejections.md)
- [Holding times of Kingman's coalescent](../../../Biology/coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Time to the most recent common ancestor](../../../Biology/coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/tmrca.md)

## Proof depends on

- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Coverage of the Clopper–Pearson interval](clopper-pearson-coverage.md)
- [Clopper–Pearson lower limit as inversion of the upper-tail test](clopper-pearson-lower-le-iff.md)
- [Clopper–Pearson upper limit as inversion of the lower-tail test](le-clopper-pearson-upper-iff.md)
- [Upper tail of the binomial law](upper-tail-binomial.md)
- [Lower tail of the binomial law](binomial-real-iic.md)
- [Validity of the doubled two-sided p-value](../multiple-testing/valid-p-values-and-false-discovery-proportion/is-valid-pvalue-two-sided.md)
- [Type I error of a p-value rejection rule](../multiple-testing/valid-p-values-and-false-discovery-proportion/type-i-error-le-of-is-valid-pvalue.md)
- [The Bonferroni procedure controls the FWER](../multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)
- [Holm's procedure controls the FWER](../multiple-testing/holm-bonferroni-method/measure-holm-familywise-error-le.md)
- [Measure Real le of has Law exp Measure](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Saturation power of the binomial gene discovery test](../../../Biology/cancer-genomics/saturation-power-for-cancer-gene-discovery/saturation-power.md)
- [Power of the upper-tail binomial test tends to one](../../../Biology/cancer-genomics/saturation-power-for-cancer-gene-discovery/tendsto-saturation-power.md)
- [Binomial symmetry](../../distributions/discrete/poisson-laws-and-binomial-thinning/map-sub-binomial.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Squeeze theorem for limits in an order topology](../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)
- [Hudson's algorithm without recombination samples Kingman's coalescent](../../../Biology/coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/hudson-s-algorithm-without-recombination-samples.md)

## Expansion

Add a page for consistency of the two exact binomial rules. For fixed $p,p_0\in[0,1]$ with $p\ne p_0$ and fixed $0<\alpha<1$, let $X_B\sim\mathrm{Bin}(B,p)$. As $B\to\infty$, each of the following probabilities tends to $1$:

- the probability that the central two-sided p-value for $p_0$ at $X_B$ is at most $\alpha$;
- the probability that the closed Clopper–Pearson interval of confidence level $1-\alpha$ at $X_B$ excludes $p_0$.

## Sources

No source read states the simulator result as a whole or the two-sided consistency result above.

- M. Thulin, "The cost of using exact confidence intervals for a binomial proportion", *Electronic Journal of Statistics* 8 (2014), 817–840, doi:10.1214/14-EJS909, §2.1, p. 819, equations (1) and (2) (equal-tailed test and Clopper–Pearson endpoint equations).
- J. Kelleher, A. M. Etheridge and G. McVean, *Efficient coalescent simulation and genealogical analysis for large sample sizes*, PLoS Computational Biology 12 (2016), e1004842, <https://ibg.colorado.edu/cdrom2019/evansL/simulation/papers/Kelleher%20et%20al.%202016%20MSPRIME%20coalescent%20simulation.PDF> (validation of a simulator against exact results; background).
- C. J. Clopper and E. S. Pearson, "The use of confidence or fiducial limits illustrated in the case of the binomial", *Biometrika* 26 (1934), 404–413, doi:10.1093/biomet/26.4.404, pp. 404–407 (central confidence limits; conditions (4) and (5) on p. 406).
- M. P. Fay, "Two-sided exact tests and matching confidence intervals for discrete data", *The R Journal* 2(1) (2010), 53–58, doi:10.32614/RJ-2010-008, p. 53 (the central two-sided p-value) and p. 54 (the binomial case).
- J. F. C. Kingman, *The coalescent*, *Stochastic Processes and their Applications* 13 (1982), 235–248, doi:10.1016/0304-4149(82)90011-4, Section 1, pp. 236–237 (equation (1.7): while there are $k$ classes, the waiting time until two of them merge has density $d_k e^{-d_k t}$, where $d_k = k(k-1)/2$).
