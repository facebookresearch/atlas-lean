# Entropy, depth and attempt budgets after finitely many attempts

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $n\ge1$, let $Q$ be a cell with [uniform law](../uniform-cell.md) $U_Q$, and let $P$ be a probability measure on $\mathbb R^n$ with $P\ll U_Q$ and finite [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) $D_{\rm KL}(P\|U_Q)$. In the [first-heavy refinement](refinement-procedure.md) for $P$ from $Q$, fix $N\ge0$. At a point $z$, let $h=h_N(z)$ be the log after $N$ attempts, let $A_N(z)$ be its length, let $D_N(z)=\ell(Q_h)-\ell(Q)$, truncated at $0$, and let $K_N(z)=D_{\rm KL}\bigl(P(\,\cdot\mid E_h)\,\|\,U_{Q_h}\bigr)$, read as a real number (an infinite value reads as $0$).

1. $A_N$, $D_N$ and $K_N$ are $P$-integrable, and

    $$
    \int A_N\,dP\le2\Bigl(1+\int D_N\,dP\Bigr).
    $$

2. If $n\ge32$, then

    $$
    \int\Bigl(K_N+\frac{n\log2}{4}\,D_N\Bigr)\,dP\le D_{\rm KL}(P\|U_Q)+\frac2e.
    $$

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Uniform Cell](../uniform-cell.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Cell](../cell.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Entropy budget along a refinement log](log-entropy-budget.md)
- [Measurability of the refinement logs](measurable-refinement-logs.md)
- [First-heavy cells are disjoint and lie above every heavy cell](first-heavy-cells.md)

## Sources

- [Source definitions of the depth gain and the number of attempts after finitely many attempts](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Rewards.lean#L35-L39)
- [Claimed proof of `integrable_truncatedAttempts`, and of the bounds on the expected residual surprisals and continuing residual steps, `truncated_reward_bounds` and `truncated_attempts_path`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/TruncatedBounds.lean#L38-L128)
- [Claimed proofs of `truncated_depth_integrable`, `truncated_KL_integrable`, `truncated_attempts_integral` and `truncated_final_budget`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/EntropyBudget.lean#L51-L149)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), proof of Lemma 5.2, the truncated estimates through (36) and (37), pp. 24–25, claimed (preprint, 27 Sep 2026)
