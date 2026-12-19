# Finite-entropy dyadic regularization with expected depth and attempts

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

For a dimension $n$, let $Q$ be a [cell](../cell.md) with [uniform law](../uniform-cell.md) $U_Q$, Lebesgue measure conditioned on the [carrier](../carrier.md) of $Q$, and let $P$ be a probability measure on $\mathbb R^n$ with $P\ll U_Q$ and finite [relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) $D_{\rm KL}(P\|U_Q)$. Run the [first-heavy refinement](refinement-procedure.md) for $P$ from $Q$. Write $T$ for its terminal log, $A$ for its number of attempts and $D$ for its depth gain, and, for a log $h$, $Q_h$ for its current cell and $P_h=P(\,\cdot\mid\{z:T(z)=h\})$ for its terminal law.

There is $n_0$ such that for every $n\ge n_0$, every such cell $Q$ and every such $P$:

1. the procedure terminates at $P$-almost every point;
2. $T$ is measurable, the countable set of logs carrying the discrete σ-algebra;
3. for every log $h$ with $P(\{z:T(z)=h\})>0$, the cell $Q_h$ is a descendant of $Q$ ($\ell(Q_h)\ge\ell(Q)$ and $Q_h\subseteq Q$, where $\ell$ is the level), and $P_h$ is [regular](regular-law.md) on $Q_h$;
4. $D$ and $A$ are $P$-integrable, and

    $$
    \int A\,dP\le2\Bigl(1+\int D\,dP\Bigr);
    $$

5. in $[0,\infty]$,

    $$
    \int D_{\rm KL}\bigl(P_{T(z)}\,\big\|\,U_{Q_{T(z)}}\bigr)\,dP(z)+\frac{\log2}{4}\,n\int D\,dP\le D_{\rm KL}(P\|U_Q)+\frac2e,
    $$

    where the first term is the integral of a $[0,\infty]$-valued function.

## Depends on

- [First-heavy refinement with residual attempts](refinement-procedure.md)
- [Regular laws on a dyadic cell](regular-law.md)
- [Cell](../cell.md)
- [Carrier](../carrier.md)
- [Uniform Cell](../uniform-cell.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)

## Proof depends on

- [Almost-sure termination of the first-heavy refinement](almost-sure-termination.md)
- [Measurability of the refinement logs](measurable-refinement-logs.md)
- [Regularity of the terminal conditional laws](terminal-regularity.md)
- [Entropy, depth and attempt budgets after finitely many attempts](truncated-budgets.md)

## Remarks

The development's comparison input for this theorem is the [Claimed statement: `GaussianFiniteEntropy.lean`, lines 198–200](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L198-L200); its proof there is a placeholder. The proof cited under Sources is the development's own.

## Sources

- [Claimed proof of `finite_expected_regularization`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/Main.lean#L12-L22)
- [Claimed proofs of the terminal depth, attempt and relative entropy budgets, `terminal_depth_integrable`, `terminal_attempts_budget` and `terminal_ennreal_budget`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Localization/TerminalBudget.lean#L12-L127)
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), Lemma 5.2 (Finite expected regularization) and its proof, pp. 24–25, claimed (preprint, 27 Sep 2026)
