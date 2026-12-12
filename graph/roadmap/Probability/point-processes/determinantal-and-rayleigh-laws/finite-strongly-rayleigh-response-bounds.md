# Finite strongly Rayleigh response and a uniform Lipschitz bound

Let $F$ be a nonempty finite set and let $X$ have a [strongly Rayleigh](binary-law-generating-models.md) probability law $\mu$ on $\{0,1\}^F$. For a field $h\in\mathbb R^F$, put $w_h(x)=\mu(x)\exp(\sum_{j\in F}h_jx_j)$ and let $\mu_h(x)=w_h(x)/\sum_{z\in\{0,1\}^F}w_h(z)$ be the [finite exponential tilt](finite-external-field-response.md). The denominator is positive. Write $m_i(h)=\mathbb E_{\mu_h}X_i$ and $C_{ij}(h)=\operatorname{Cov}_{\mu_h}(X_i,X_j)$.

For every $i\in F$ and $h\in\mathbb R^F$, the covariance row satisfies

$$
\sum_{j\in F}|C_{ij}(h)|\le 2m_i(h)\bigl(1-m_i(h)\bigr)\le\frac12.
$$

For every $i\in F$, $h,h'\in\mathbb R^F$, and real $D\ge 0$ with $|h_j-h'_j|\le D$ for every $j\in F$, the response satisfies

$$
|m_i(h)-m_i(h')|\le\frac D2.
$$

There is no nondegeneracy hypothesis on the individual coordinates; the bounds include $m_i(h)=0$ or $1$ and include $D=0$.

## Depends on

- [Strongly Rayleigh generating polynomials and determinantal cylinder laws](binary-law-generating-models.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Expectation under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/expectation.md)
- [Covariance under a finite weight](../../moments/finite-probability-moments-least-squares-and-mod/covariance.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Covariance derivative of a finite exponential tilt](finite-external-field-response.md): the exponential tilt and its moments.

## Proof depends on

- [Positive external fields preserve the strongly Rayleigh property](strongly-rayleigh-external-field.md)
- [Covariance row sums of strongly Rayleigh laws](strongly-rayleigh-covariance-rows.md)
- [Negative dependence and Poisson-binomial counts under strongly Rayleigh measures](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/strongly-rayleigh-negative-dependence.md)
- [Covariance derivative of a finite exponential tilt](finite-external-field-response.md)
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Remarks

The two bounds are the last two conjuncts of the pinned theorem below. The first conjunct is the coordinate derivative identity, which is stated for arbitrary finite binary laws on [Covariance derivative of a finite exponential tilt](finite-external-field-response.md).

Claimed statement: [`OAI.Problem336AdditiveD139.finite_strongly_rayleigh_response`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L132-L145), the comparison input. See also the [scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/231.md).

## Sources

- OpenAI, pinned proof [`OAI.Problem336AdditiveD139.finite_strongly_rayleigh_response`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/Main.lean#L21-L37), especially the last two conjuncts at lines 27–33, with the [definitions of stability and tilt](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/StrongRayleigh/Model.lean#L37-L96) and the [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/StronglyRayleighDPP.json#L2-L17).
- [StronglyRayleighDPP kernel receipt, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/StronglyRayleighDPP.json).
- OpenAI, [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026.pdf), unrefereed preprint, 25 September 2026, §6, Lemma 6.1, equations (6.1)–(6.2), p. 16 (context and the equivalent maximum-norm form).
