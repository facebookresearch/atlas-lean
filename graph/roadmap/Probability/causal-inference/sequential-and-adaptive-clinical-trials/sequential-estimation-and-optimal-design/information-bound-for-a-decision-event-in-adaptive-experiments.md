# Information bound for an event at the stopping time of an adaptive experiment

In the [adaptive experiment model](adaptive-experiments-and-sequential-tests.md), fix a policy, two distinct hypotheses $i,j$ and a stopping time $N$ finite almost surely under $\mathbb P_i$ and under $\mathbb P_j$, with $\mathbb E_iN<\infty$. Let $T_e(N)$ be the number of uses of experiment $e$ through time $N$. For every event $A$ observable at $N$,

$$
\operatorname{kl}\bigl(\mathbb P_i(A),\mathbb P_j(A)\bigr)\le\sum_{e\in\mathcal E}\mathbb E_i[T_e(N)]\,D_{ij}(e),
$$

where $\operatorname{kl}$ is binary relative entropy in nats.

## Depends on

- [Adaptive experiments and sequential tests](adaptive-experiments-and-sequential-tests.md)
- [Binary relative entropy](../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy.md)

## Proof depends on

- [Stopped likelihood ratios and Wald's identity for adaptive experiments](stopped-adaptive-likelihood-ratios.md): the change of measure $\mathbb P_j(A)=\mathbb E_i[\mathbf 1_A e^{-Z_{ij}(N)}]$, integrability of $Z_{ij}(N)$ and Wald's identity.
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): applied to the convex function $t\mapsto e^{-t}$.
- [Normalizing a measure on an event](../../../foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md): conditioning on $A$ when $\mathbb P_i(A)>0$.
- Conditioning on an event of positive finite mass gives a probability measure (Mathlib, `ProbabilityTheory.cond_isProbabilityMeasure`), and integrals scale with the measure (Mathlib, `MeasureTheory.integral_smul_measure`).
- [Convexity of the real exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/convex-on-exp.md): $t\mapsto e^{-t}$ is convex.
- The logarithm is monotone on $(0,\infty)$ (Mathlib, `Real.log_le_log`).
- [Formula for finite binary relative entropy](../../../../InformationTheory/information-inequalities/binary-relative-entropy/binary-relative-entropy-eq-of-real.md): the two-term formula.
- The integral against the restriction of a measure to a measurable event equals the integral of the indicator-multiplied function (Mathlib, `MeasureTheory.integral_indicator`).

## Related topics

- [Change of measure at a bandit stopping time](../../../../ComputerScience/machine-learning/reinforcement-learning/bandits-and-exploration/best-arm-identification/binary-relative-entropy-le-stopped-pull-2.md): the same bound for bandits with real rewards.

## Expansion

- Formalize the information bound for an event at the stopping time of an adaptive experiment.

## Sources

- The result is derived here.
