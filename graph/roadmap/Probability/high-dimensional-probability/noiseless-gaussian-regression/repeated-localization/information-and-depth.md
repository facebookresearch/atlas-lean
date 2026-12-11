# Information and depth bounds for repeated dyadic localization

There are absolute constants $c>0$ and $n_0\in\mathbb N$ with the following property. For every $C_0>0$ there is $C>0$ such that the following holds for all integers $n\ge n_0$, $N\ge1$, and $t\ge0$. Set $k=\lfloor n/16\rfloor$ and $m=\lfloor n/8\rfloor$, and suppose

$$
(2/m+\exp(-ck))\log N\le C_0(n+1).
$$

Use the [dyadic localization model](../models/dyadic-cell-localization-model.md) with $Z$ uniform on $Q_0=[-1/(2\sqrt n),1/(2\sqrt n))^n$. Each of the $t$ blocks has $k$ fresh independent standard Gaussian rows in $\mathbb R^{n+1}$. The rule for each block and preceding message history is an arbitrary measurable probability kernel to $[N]=\{0,\ldots,N-1\}$, evaluated on the rows and their exact inner products with $(Z,\sqrt{1-\|Z\|_2^2})$. The joint law of $Z$ and the full message history $W$ weights each history slice of the cube prior by the product of the block probabilities, each integrated over that block's Gaussian rows.

There is a sequence of measurable, finite-range disclosures $D_i$ on the signal and the message prefix through block $i$. Each value is an aligned half-open dyadic cell of $Q_0$, with natural level $J$ and side length $1/(\sqrt n\,2^J)$. For every $z\in Q_0$ and every full history, including histories of zero likelihood, the disclosed cells contain $z$, lie in $Q_0$, and are nested in time. Write $D=(D_i)_{i=1}^t$ and let $J_t$ be the last level for $t>0$ and zero for $t=0$. For this choice one has

$$
I(Z;(W,D))\le C(n+1)t,
\qquad \mathbb E[J_t]\le Ct.
$$

Here $I$ is the KL divergence of the joint law from the product of its two marginals, in nats and in $[0,\infty]$. The depth expectation is the real integral under the unaugmented signal–history law. The widths use natural floor division. The divisions in the displayed bound are real, with $x/0=0$ as in the pinned Lean statement, so $2/m$ is read as $0$ when $m=0$. The theorem concerns the uniform-cube, spherical-chart experiment, not arbitrary signal priors or independent substitutes for the actual row–label pair.

## Depends on

- [Dyadic cell disclosures and Gaussian block localization](../models/dyadic-cell-localization-model.md)
- [Initial cube](../initial-cube.md)
- [Cube prior](../cube-prior.md)
- [Spherical chart](../chart.md)
- [Dyadic cell](../cell.md)
- [Cell carrier](../carrier.md)
- [Gaussian block rule](../block-rule.md)
- [Gaussian-integrated block output law](../on-signal.md)
- [Rules on past output histories](../rules.md)
- [Full message history](../history.md)
- [History prefix](../prefix.md)
- [Joint experiment law](../experiment-law.md)
- [Disclosure](../disclosure.md)
- [Valid disclosure](../valid-disclosure.md)
- [Augmented history map](../transcript-map.md)
- [Final level](../final-level.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Uniform information cost for one exact Gaussian block](uniform-block-information-cost.md)
- [Realizing a Gaussian history by a finite refinement](realized-history-refinement.md)
- [Data processing for relative entropy](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)

## Expansion

Besides the pages above, the pinned proof uses the following results about the finite channels of [Realizing a Gaussian history by a finite refinement](realized-history-refinement.md). A good expansion states them as pages and links them under `## Proof depends on`:

- **The information lower bound for a refined state**, `OAI.RepeatedLocalization.AnalysisState.information_lower` ([`StateExpectation.lean`, lines 157–182](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateExpectation.lean#L157-L182)): for $n>0$, $n\log2\sum_j a_j\operatorname{level}(Q_j)\le\mathcal I_{\mu_0}(p)$. It rests on `OAI.RepeatedLocalization.infoContribution_support_lower` ([`ChannelProducts.lean`, lines 76–81](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/ChannelProducts.lean#L76-L81)). Let $\mu$ be a probability law, $S$ a measurable set with $\mu(S)>0$, and $p$ a measurable function with values in $[0,1]$ that vanishes almost everywhere outside $S$, and put $a=\int p\,d\mu$. Then $-a\log\mu(S)\le\int p\log p\,d\mu-a\log a$.
- **The information of a finite channel**, `OAI.RepeatedLocalization.FiniteChannel.klDiv_law` ([`ChannelEntropy.lean`, lines 218–220](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/ChannelEntropy.lean#L218-L220)): for a finite channel $p$ on a probability space $(\alpha,\mu)$, the KL divergence of the joint law of the input and output from the product of its marginals is $\mathcal I_\mu(p)$ embedded in $[0,\infty]$ by taking its nonnegative part.
- **The transfer from the refined state to the disclosed history**, `OAI.RepeatedLocalization.Realization.information_le` and `Realization.level_eq` ([`TranscriptLaw.lean`, lines 99–110](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/TranscriptLaw.lean#L99-L110)): let $n>0$ and take a realization of the refined state whose channel coarsens to the history channel of the given rules. The information of the augmented history is at most the state's information embedded in $[0,\infty]$ by taking its nonnegative part, and the expected final level equals $\sum_j a_j\operatorname{level}(Q_j)$.

## Remarks

- [Claimed statement in the comparator, lines 104–106](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L104-L106), with [its definitions and proposition, lines 11–102](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L11-L102). The comparator is a statement, not the proof cited below.

## Sources

- OpenAI Math, [`OAI.RepeatedLocalization.repeated_localization`, solution lines 22–71](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/Main.lean#L22-L71) and [its exact model and statement, lines 10–101](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Model.lean#L10-L101).
