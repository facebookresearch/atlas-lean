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

Here $I$ is the KL divergence of the joint law from the product of its two marginals, in nats and in $[0,\infty]$. The depth expectation is the real integral under the unaugmented signal–history law. The widths use natural floor division, and the divisions in the displayed bound are real ones, with the source's totalized inverse convention. The theorem concerns the uniform-cube, spherical-chart experiment, not arbitrary signal priors or independent substitutes for the actual row–label pair.

## Depends on

- [Dyadic cell disclosures and Gaussian block localization](../models/dyadic-cell-localization-model.md)
- [Joint experiment law](../experiment-law.md)
- [Valid disclosure](../valid-disclosure.md)
- [Augmented history map](../transcript-map.md)
- [Final level](../final-level.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Uniform information cost for one exact Gaussian block](uniform-block-information-cost.md)
- [Realizing a Gaussian history by a finite refinement](realized-history-refinement.md)
- [Data processing for relative entropy](../../../../InformationTheory/information-inequalities/data-processing-inequality/kl-div-map-le.md)

## Remarks

- [Claimed statement in the comparator, lines 104–106](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L104-L106), with [its definitions and proposition, lines 11–102](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L11-L102). The comparator is a statement, not the proof cited below.

## Sources

- OpenAI Math, [`OAI.RepeatedLocalization.repeated_localization`, solution lines 22–71](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/Main.lean#L22-L71) and [its exact model and statement, lines 10–101](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Model.lean#L10-L101).
- Pinned proof locators: [depth and information bounds from the channel state, lines 157–194](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateExpectation.lean#L157-L194) and [transfer to the augmented information and final depth, lines 99–110](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/TranscriptLaw.lean#L99-L110).
