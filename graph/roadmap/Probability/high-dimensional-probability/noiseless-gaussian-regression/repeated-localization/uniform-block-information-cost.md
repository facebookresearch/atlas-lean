# Uniform information cost for one exact Gaussian block

Let $n\ge32$ and $N\ge1$ be integers, and let $C_0\in\mathbb R$ satisfy

$$
\left(\frac{2}{\lfloor n/8\rfloor}+\exp\bigl(-\tfrac12\lfloor n/16\rfloor\bigr)\right)\log N\le C_0(n+1).
$$

In the [dyadic localization model](../models/dyadic-cell-localization-model.md), take any probability law $\mu$ on $\mathbb R^n$, a dyadic cell $Q$ with $\mu(Q)=1$, and a real $B\ge1$. Assume that every dyadic cell $R\subseteq Q$ of level $\operatorname{level}(Q)+\ell$ has mass at most $B2^{-n\ell/2}$, for every integer $\ell\ge0$.

For any [block rule](../block-rule.md) $r$, let $p_w(z)$ be the probability of the output $w\in[N]$ obtained by integrating $r((X,Xs(z)),w)$ over the fresh standard Gaussian block $X$, where $s$ is the spherical chart of the cube. Put $a_w=\int p_w(z)\,d\mu(z)$, and write the finite-output information as

$$
\mathcal I_\mu(p)=\sum_{w\in[N]}\left(\int p_w(z)\log p_w(z)\,d\mu(z)-a_w\log a_w\right),
$$

with $0\log0=0$. Then

$$
\mathcal I_\mu(p)\le (K+C_0)(n+1)+\log B,
$$

where $K=2\log(4T V)+3$, $T=13\max(1,3e\sqrt{\pi})$, and $V=4e\sqrt{\pi}$. The divisions outside the integer floor expressions and the logarithms are real; the logarithms are natural. There is no separate positivity hypothesis on $C_0$. This is the one-block bound for the actual row–label input under dyadic mass control, not a bound for arbitrary input measures without that condition.

## Depends on

- [Dyadic cell disclosures and Gaussian block localization](../models/dyadic-cell-localization-model.md)
- [Dyadic cell](../cell.md)
- [Cell carrier](../carrier.md)
- [Gaussian block rule](../block-rule.md)
- [Gaussian-integrated block output law](../on-signal.md)
- [Coordinate cube and chart](../chart.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Expansion

The pinned proof applies one estimate and rewrites its exponent. A good expansion states that estimate as a page and links it under `## Proof depends on`:

- **The actual-block estimate**, `OAI.RepeatedLocalization.actual_block_information` ([`BlockInformation.lean`, lines 154–160](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/BlockInformation.lean#L154-L160)): for integers $n\ge32$ and $N\ge1$, a dyadic cell $Q$, a probability law $\mu$ on $\mathbb R^n$ giving the complement of $Q$ mass zero, a real $B\ge1$ with the dyadic mass bound above, and any block rule,

    $$
    \mathcal I_\mu(p)\le K(n+1)+\log B+\left(\frac{2}{\lfloor n/8\rfloor}+\exp\bigl(-\lfloor n/16\rfloor/2\bigr)\right)\log N.
    $$

## Sources

- OpenAI Math, [`OAI.RepeatedLocalization.actual_uniform_blockCost`, solution lines 120–130](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateInformation.lean#L120-L130); [uniform-cost predicate at lines 80–83](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateInformation.lean#L80-L83).
- [Dyadic mass bound and tube constant](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/ChartGeometry.lean#L223-L242), [label-volume constant](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/LabelBounds.lean#L149-L151), [information constant](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/LabelBounds.lean#L256-L259), and [finite-output information](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/ScoreBounds.lean#L18-L19).
