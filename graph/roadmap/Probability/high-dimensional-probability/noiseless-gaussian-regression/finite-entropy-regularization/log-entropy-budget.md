# Entropy budget along a refinement log

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge1$, let $Q$ be a cell with [uniform law](../uniform-cell.md) $U_Q$, and let $P$ be a probability measure on $\mathbb R^n$ with $P\ll U_Q$ and finite [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) $D_{\rm KL}(P\|U_Q)$. In the [first-heavy refinement](refinement-procedure.md) for $P$ from $Q$, let $h=(a_1,\dots,a_k)$ be a log whose event has $P(E_h)>0$. For $0\le i\le k$, let $s_i$ be the state of $(a_1,\dots,a_i)$, with current cell $C_i$ and event $E_i$; so $s_0$ is the initial state. When $s_{i-1}$ has not stopped, let $q_i$ be the mass under $P(\,\cdot\mid E_{i-1})$ of the residual of $C_{i-1}$ for that law. Put

$$
J(h)=\sum_{\substack{1\le i\le k:\ s_{i-1}\text{ not stopped},\\ a_i=\bot}}\bigl(-\log q_i\bigr),
$$

with $\log0=0$. Then $D_{\rm KL}\bigl(P(\,\cdot\mid E_h)\,\|\,U_{Q_h}\bigr)<\infty$, and

$$
P(E_h)\Bigl(D_{\rm KL}\bigl(P(\,\cdot\mid E_h)\,\big\|\,U_{Q_h}\bigr)+\frac{n\log2}{2}\bigl(\ell(Q_h)-\ell(Q)\bigr)\Bigr)
\le\int_{E_h}\log\frac{dP}{dU_Q}\,dP+P(E_h)\,J(h).
$$

Here $\ell(Q_h)-\ell(Q)$ is truncated at $0$, and $\log\frac{dP}{dU_Q}$ is the log-likelihood ratio of the relative entropy page: the logarithm of the Radon–Nikodym derivative, read as a real number, with $\log0=0$.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Uniform Cell](../uniform-cell.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Cell](../cell.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Measurable Set carrier](../measurable-set-carrier.md)
- [Volume carrier](../volume-carrier.md)

## Expansion

Give pages to the development's other ingredients of this proof, and list them under Proof depends on:

- the relative entropy of conditioned laws: for probability measures $P\ll\nu$ with $D(P\|\nu)<\infty$ and measurable sets $E\subseteq R$ with $P(E)>0$ and $\nu(R)>0$, the relative entropy $D\bigl(P(\,\cdot\mid E)\,\big\|\,\nu(\,\cdot\mid R)\bigr)$ is finite and $P(E)\,D\bigl(P(\,\cdot\mid E)\,\big\|\,\nu(\,\cdot\mid R)\bigr)=\int_E\log\frac{dP}{d\nu}\,dP-P(E)\log P(E)+P(E)\log\nu(R)$ (`klDiv_cond_cond`);
- the surprisal bound for the event of a log: if $P(Q)=1$ and $P(E_h)>0$, then $-\log P(E_h)\le\frac{n\log2}{2}\bigl(\ell(Q_h)-\ell(Q)\bigr)+J(h)$ (`path_label_surprisal`);
- the uniform mass of a descendant: for $n\ge1$ and a descendant $R$ of a cell $C$, $U_C(R)=2^{-n(\ell(R)-\ell(C))}$ (`uniformCell_descendant_mass`);
- the conditioned uniform law: for a descendant $R$ of a cell $C$, $U_C(\,\cdot\mid R)=U_R$ (`uniformCell_cond`);
- the event of a log: for every measure $P$, cell $Q$ and log $h$, the event $E_h$ is measurable (`state_event_measurable`) and $E_h\subseteq Q_h$ (`state_event_subset_cell`), and $Q_h$ is a descendant of $Q$ whenever $P(E_h)>0$ (`positive_event_descendant`).

## Sources

- [Claimed proof of `historyKL_ne_top_budget`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/EntropyBudget.lean#L13-L49)
- [Source definition of the residual surprisals and their sum along a log](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Rewards.lean#L12-L27)
- [Claimed proof of the surprisal bound for the event of a log, `path_label_surprisal`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Rewards.lean#L123-L171)
- [Claimed proof of the relative entropy of conditioned laws, `klDiv_cond_cond`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/EntropyChain.lean#L84-L113)
- [Claimed proof of the uniform mass of a descendant, `uniformCell_descendant_mass`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/ConditionalLaws.lean#L45-L55)
- [Claimed proof of the conditioned uniform law, `uniformCell_cond`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/ConditionalLaws.lean#L32-L36)
- [Claimed proofs of `state_event_measurable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/History.lean#L75-L85) and [of `state_event_subset_cell`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/History.lean#L97-L114), and [of `positive_event_descendant`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Rewards.lean#L103-L106)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=23), equation (33), p. 23, and the density updates and path inequality (35) in the proof of Lemma 5.2, p. 24, claimed (preprint, 27 Sep 2026)
