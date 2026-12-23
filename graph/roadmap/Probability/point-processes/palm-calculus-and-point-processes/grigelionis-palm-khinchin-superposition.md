# Grigelionis-Palm-Khinchin theorem on superposition of sparse point processes

Superposing many independent sparse point processes produces, in the limit, a Poisson process exactly when single points dominate and multiple points become negligible.

**Theorem (Grigelionis; Palm–Khinchin).** For each $n$ let $N_{n,1},\dots,N_{n,m_n}$ be independent point processes on $[0,\infty)$ forming a null array: $\max_{i\le m_n}\Pr(N_{n,i}(A)\ge1)\to0$ for every bounded Borel $A$. Let $\mu$ be a locally finite diffuse measure on $[0,\infty)$. Then $\sum_{i=1}^{m_n}N_{n,i}$ converges in distribution to a Poisson process with intensity $\mu$ if and only if, for every bounded interval $A$,

$$\sum_{i=1}^{m_n}\Pr\bigl(N_{n,i}(A)\ge1\bigr)\to\mu(A),\qquad \sum_{i=1}^{m_n}\Pr\bigl(N_{n,i}(A)\ge2\bigr)\to0 .$$

In particular, let $F$ be a distribution function on $(0,\infty)$ with $F(0)=0$ and finite mean $m$, and for each $n$ let $N_{n,1},\dots,N_{n,n}$ be independent stationary renewal processes whose interarrival times have the law of $nU$, $U\sim F$ (time-dilated copies of one renewal law). Then $\sum_{i=1}^nN_{n,i}$ converges in distribution to a homogeneous Poisson process of rate $1/m$.

## Depends on

- [Locally finite counting measure](../../high-dimensional-probability/random-matrices/poisson-level-spacing/is-locally-finite-counting.md)
- [Vague topology](../../high-dimensional-probability/random-matrices/poisson-level-spacing/vague-topology.md)
- [Convergence in distribution for the vague topology](../../high-dimensional-probability/random-matrices/poisson-level-spacing/converges-in-distribution-vague.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Poisson process](../poisson-processes/is-poisson-process.md)
- [Renewal processes](../renewal-processes/renewal-processes.md)

## Proof depends on

- [Renyi's theorem: void probabilities determine simple point processes](renyi-void-probability-theorem.md)
- [Kallenberg's convergence criterion for point processes](kallenberg-point-process-convergence-criterion.md)
- [Elementary renewal theorem](../renewal-processes/elementary-renewal-theorem.md)
- [Two-sided bound for $\log(1 - x)$](../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-bounds.md)
- [Poisson point process with finite intensity](../poisson-point-processes/poisson-point-process.md)
- [Point counts of a Poisson point process are Poisson](../poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Time-average laws of excess and age](../renewal-age-and-excess/time-average-excess-and-age-laws.md)
- [Density of the equilibrium residual measure](../../queueing-theory/equilibrium-residual-service-measures/equilibrium-residual-measure-eq-with-den.md)
- [Renewal function of the equilibrium renewal process](../renewal-processes/lintegral-count-of-has-law-equilibrium-r.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [The cdf is continuous exactly at the non-atoms](../../distributions/distribution-functions/cumulative-distribution-function/continuous-at-cdf-iff-measure-singleton.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- B. Grigelionis, On the convergence of sums of random step processes to a Poisson process, Theory of Probability and Its Applications 8 (1963), 177-182, <https://doi.org/10.1137/1108017>.
- D. J. Daley and D. Vere-Jones, An Introduction to the Theory of Point Processes, Volume II: General Theory and Structure, 2nd ed., Springer (2008), Chapter 11, Section 11.2, <https://doi.org/10.1007/978-0-387-49835-5>.
