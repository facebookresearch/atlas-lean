# Chen–Stein Poisson approximation: two moments suffice

Let $(X_\alpha)_{\alpha \in I}$ be [Bernoulli random variables](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md) with $p_\alpha = EX_\alpha > 0$, $W = \sum_\alpha X_\alpha$ and $\lambda = EW \in (0, \infty)$, and choose for each $\alpha$ a neighbourhood of dependence $B_\alpha \ni \alpha$. Define $b_1 = \sum_\alpha\sum_{\beta \in B_\alpha} p_\alpha p_\beta$, $b_2 = \sum_\alpha\sum_{\beta \in B_\alpha, \beta \ne \alpha} E[X_\alpha X_\beta]$, $b_3 = \sum_\alpha E\bigl|E[X_\alpha - p_\alpha \mid \sigma(X_\beta : \beta \in I \setminus B_\alpha)]\bigr|$, using the [conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) given the whole configuration outside $B_\alpha$, and $b'_3 = \sum_\alpha E\bigl|E[X_\alpha - p_\alpha \mid \sum_{\beta \in I \setminus B_\alpha} X_\beta]\bigr|$, which conditions only on the number of occurrences outside $B_\alpha$ (Arratia, Goldstein and Gordon 1989, pp. 10–11). Since that sum is a function of the outside configuration, the tower property writes the conditional expectation given the outside count as the conditional expectation, given that count, of the conditional expectation given the outside configuration, and conditional Jensen then gives $b'_3 \le b_3$, and the inequality can be strict. With $Z$ Poisson with mean $\lambda$, the source measures distance by the norm $\|\mathcal L(W) - \mathcal L(Z)\| = \sup_{\|h\| = 1}|Eh(W) - Eh(Z)| = 2\sup_A|P(W \in A) - P(Z \in A)|$, which is twice the [total variation distance](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md) $d_{TV}(\mathcal L(W), \mathcal L(Z))$. Arratia, Goldstein and Gordon (1989, Theorem 1) prove the scalar bounds with $b'_3$:

$$\|\mathcal L(W) - \mathcal L(Z)\| \le 2\Bigl[(b_1 + b_2)\frac{1 - e^{-\lambda}}{\lambda} + b'_3\,(1 \wedge 1.4\lambda^{-1/2})\Bigr] \le 2(b_1 + b_2 + b'_3)$$

and, for the zero event, the refined bound $|P(W = 0) - e^{-\lambda}| \le (b_1 + b_2 + b'_3)\frac{1 - e^{-\lambda}}{\lambda}$, with the coarser consequence $|P(W = 0) - e^{-\lambda}| \le (1 \wedge \lambda^{-1})(b_1 + b_2 + b'_3)$. Because $b'_3 \le b_3$, all of these also hold with $b_3$ in place of $b'_3$. Their Theorem 2 gives the process version, which uses $b_3$: in the same norm, the distance between the law of $(X_\alpha)_{\alpha \in I}$ and that of independent Poisson variables with means $p_\alpha$ is at most $2(2b_1 + 2b_2 + b_3)$.

## Remarks

Related results, each stated on its own page in the topic of the Chen–Stein Poisson approximation, for a nonempty countable index set: [Poisson approximation for the number of occurrences](../chen-stein-poisson-approximation/tv-dist-law-wto-nat-poisson-le.md) (Theorem 1, the bound in total variation), the [probability of no occurrence](../chen-stein-poisson-approximation/abs-prob-w-eq-zero-sub-exp-le.md) (the zero event), [$b'_3 \le b_3$](../chen-stein-poisson-approximation/b-le-b.md) and [Poisson process approximation](../chen-stein-poisson-approximation/tv-dist-process-le.md) (Theorem 2). Their coarser forms carry $b_3$ where this page has $b'_3$ (the zero-event one when $b_1 + b_2 + b_3 < \infty$).

## Depends on

- [Total variation distance between finite measures](../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Poisson law as a probability measure](poisson-prob-measure.md)
- [Bernoulli random variable](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md): independence of the coordinate family of Poisson variables in the process version

## Proof depends on

- [Tower property of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md): its second equality, conditioning the outside-configuration expectation again on the outside count to obtain $b'_3 \le b_3$

## Expansion

1. The setting: dependent Bernoulli variables, neighbourhoods of dependence, and the quantities $b_1, b_2, b_3, b'_3$ (neighbourhood size, expected number of neighbouring occurrences, and dependence on the outside configuration or only on the outside count), with $b'_3 \le b_3$.
2. Stein's equation for the Poisson law and the bounds on its solution, with the factors $(1 - e^{-\lambda})/\lambda$ and $1 \wedge 1.4\lambda^{-1/2}$ (Lemma 1).
3. Theorem 1 with $b'_3$, from the local decomposition $W = X_\alpha + \sum_{\beta \in B_\alpha\setminus\{\alpha\}} X_\beta + \sum_{\beta \notin B_\alpha} X_\beta$ in Section 5, and the refined bound for $P(W = 0)$ with its coarser consequence.
4. Theorem 2 via the finite-dimensional bound for a partition of $I$, and the comparison with independent events (Theorem 3).
5. Applications to sequence matching and other examples in the source, as separate statements; independent trials recover [Poisson convergence in law (binomial approximation)](../../../Probability/central-limit-theorems/poisson-limit-theorem/tendsto-binomial-poisson-approx.md) as a special case.

## Sources

- R. Arratia, L. Goldstein and L. Gordon, Two moments suffice for Poisson approximations: the Chen–Stein method, Ann. Probab. 17 (1989), 9–25, Theorems 1 and 2. <https://doi.org/10.1214/aop/1176991491>
