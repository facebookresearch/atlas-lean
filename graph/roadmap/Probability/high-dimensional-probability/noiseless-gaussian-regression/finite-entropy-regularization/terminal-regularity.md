# Regularity of the terminal conditional laws

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge32$, let $Q$ be a cell with [uniform law](../uniform-cell.md) $U_Q$, and let $P$ be a probability measure on $\mathbb R^n$ with $P\ll U_Q$ and finite [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) $D_{\rm KL}(P\|U_Q)$. In the [first-heavy refinement](refinement-procedure.md) for $P$ from $Q$, let $h$ be a log with $P(\{z:T(z)=h\})>0$. Then:

1. the cell $Q_h$ is a descendant of $Q$: $\ell(Q_h)\ge\ell(Q)$ and $Q_h\subseteq Q$;
2. the terminal law $P_h$ is [regular](regular-law.md) on $Q_h$;
3. $D_{\rm KL}(P_h\|U_{Q_h})<\infty$.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Regular laws on a dyadic cell](regular-law.md)
- [Uniform Cell](../uniform-cell.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Cell](../cell.md)
- [Carrier](../carrier.md)

## Proof depends on

- [Almost-sure termination of the first-heavy refinement](almost-sure-termination.md)
- [Conditioning on a residual of mass at least one half gives a regular law](regular-after-heavy-residual.md)
- [Entropy budget along a refinement log](log-entropy-budget.md)

## Sources

- [Claimed proof of `terminal_regular`, with the regularity of stopped states `history_regular_of_stopped`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Termination.lean#L136-L181)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), proof of Lemma 5.2, third paragraph, p. 24, claimed (preprint, 27 Sep 2026)
