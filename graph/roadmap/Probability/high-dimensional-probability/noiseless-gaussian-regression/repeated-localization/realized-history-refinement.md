# Realizing a Gaussian history by a finite refinement

Fix integers $n>0$, $N,t\ge0$, any rules for the $t$ blocks in the [dyadic localization model](../models/dyadic-cell-localization-model.md), and a real number $L$. Assume the following uniform block cost: for any dyadic cell $Q$, any probability $\mu$ on $\mathbb R^n$ with $\mu(Q)=1$, and any $B\ge1$ such that $\mu(R)\le B2^{-n\ell/2}$ for each cell $R\subseteq Q$ at level $\operatorname{level}(Q)+\ell$ for every $\ell\ge0$, every block rule has finite-output information at most $L+\log B$. The information uses the rule integrated against the actual Gaussian rows and their exact labels at each signal.

For a finite family of nonnegative, measurable probabilities $p_j(z)$ with $\sum_j p_j(z)=1$ at every $z$, define $a_j=\int p_j(z)\,d\mu(z)$ and

$$
\mathcal I_\mu(p)=\sum_j\left(\int p_j(z)\log p_j(z)\,d\mu(z)-a_j\log a_j\right),
$$

using natural logarithms and $0\log 0=0$. The same definition applies to the single-block output probabilities and to the finite channel below.

Then there exist a finite index set $A$, such a channel $p$ on $\mathbb R^n$ with output $A$, cells $Q_j$ and real numbers $B_j\ge1$ for $j\in A$, and a map $f:A\to[N]^t$, where $[N]=\{0,\ldots,N-1\}$. For the cube prior $\mu_0$, the posterior $p_j\,d\mu_0/a_j$ at each positive-mass $j$ gives $Q_j$ mass one and satisfies the dyadic mass bound above with $Q_j,B_j$; no such requirements apply at zero-mass indices. The probabilities coarsened by $f$, $\sum_{j:f(j)=w}p_j(z)$, equal the [history likelihood](../history-likelihood.md) at every $z,w$. With $a_j$ computed under $\mu_0$, the state satisfies

$$
\mathcal I_{\mu_0}(p)+\sum_j a_j\log B_j
 -\bigl(n/2+2\bigr)\log 2\sum_j a_j\operatorname{level}(Q_j)
\ \le\ t\bigl(L+2\log 2+1\bigr).
$$

The state has a realization with the following data and properties:

- Each disclosure is measurable and has finite range as a function of the signal and the message prefix through that block.
- A measurable reader $r(z,w)\in A$ satisfies $f(r(z,w))=w$ for every signal and full history, and $r(z,f(j))=j$ whenever $p_j(z)>0$.
- Each index $j$ has a trace of cells, one per block. The trace at $r(z,w)$ agrees with the disclosures on the successive prefixes of $w$ for every $z,w$. Each trace lies in the initial cube, contains $Q_j$ at each step, and is nested. Each $Q_j$ lies in the initial cube, and $z\in Q_{r(z,w)}$ holds for every $z$ in the initial cube and every $w$.
- The final disclosed level equals $\operatorname{level}(Q_{r(z,w)})$ for every $z,w$, using level zero for an empty history.

This statement is conditional on the uniform block cost, and concerns finite histories of the fixed Gaussian cube experiment. It is not a stopping theorem for arbitrary finite-entropy initial laws.

## Depends on

- [Dyadic cell disclosures and Gaussian block localization](../models/dyadic-cell-localization-model.md)
- [Cube prior](../cube-prior.md)
- [Initial cube](../initial-cube.md)
- [Dyadic cell](../cell.md)
- [Cell carrier](../carrier.md)
- [Gaussian block rule](../block-rule.md)
- [Gaussian-integrated block output law](../on-signal.md)
- [Rules on past output histories](../rules.md)
- [Full message history](../history.md)
- [History prefix](../prefix.md)
- [History likelihood](../history-likelihood.md)
- [Disclosure](../disclosure.md)
- [Final level](../final-level.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Measurability of the history likelihood](../measurable-history-likelihood.md)

## Expansion

The pinned proof is an induction on the number of blocks $t$. A good expansion states the following as pages and links them under `## Proof depends on`:

- **The initial state and realization** ([`StateExpectation.lean`, lines 216–239](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateExpectation.lean#L216-L239), and [`Realization.lean`, lines 64–80](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/Realization.lean#L64-L80)): for $t=0$, the one-index channel equal to $1$, with the root cell and $B=1$, has potential zero, and it is realized by the empty disclosure sequence.
- **The one-step realized refinement**, `OAI.RepeatedLocalization.analysis_extension_realized` with its extension witness ([`Refinement.lean`, lines 22–39](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/Refinement.lean#L22-L39)). Let $n>0$ and suppose that at every index of positive mass, the posterior's finite-output information for that index's next-block channel is at most $L+\log B_j$. Then there are a refined state and a map to (old index, new message) such that the refined channel coarsens to the composed channel and the potential increases by at most $L+2\log2+1$. The witness chooses the new index measurably for each pair of old index and new message. Every child cell lies in its parent cell; the chosen child contains the signal whenever the signal lies in that parent cell.
- **The extension of a realization along such a witness**, `OAI.RepeatedLocalization.extendRealization` ([`RealizationStep.lean`, lines 27–30](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/RealizationStep.lean#L27-L30)).
- **The history-channel recurrence**, `OAI.RepeatedLocalization.historyChannel_succ` ([`StateInformation.lean`, lines 64–72](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateInformation.lean#L64-L72)): composing the history channel of the first $t$ blocks with the channel of block $t+1$, and appending the new message, gives the history channel of $t+1$ blocks.

## Sources

- OpenAI Math, [`OAI.RepeatedLocalization.history_analysis_realized`, solution lines 21–67](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/History.lean#L21-L67); [channel state and potential, lines 129–149](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateExpectation.lean#L129-L149); [realization, lines 37–52](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/Realization.lean#L37-L52); and [uniform block cost, lines 80–83](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Dyadic/StateInformation.lean#L80-L83).
