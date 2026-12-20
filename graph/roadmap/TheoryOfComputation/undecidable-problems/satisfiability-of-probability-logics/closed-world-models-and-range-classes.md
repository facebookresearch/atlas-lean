# Closed-world causal models and their range classes

A structural causal model has endogenous variables $\mathcal V$, exogenous variables $\mathcal U$, a probability measure on a $\sigma$-algebra of joint exogenous settings, and a structural function $f_V$ for each $V\in\mathcal V$. Given the exogenous setting and the values of the other endogenous variables, $f_V$ determines the value of $V$. The model is **recursive** if there is a well-order on $\mathcal V$ such that, for each fixed exogenous setting, agreement on the variables preceding $V$ suffices for agreement of the outputs of $f_V$.

An intervention on a set $S$ of endogenous variables specifies one tuple $x\in\prod_{V\in S}\operatorname{Val}(V)$. It replaces $f_V$ by the constant function with value $x_V$ for $V\in S$, leaving every other structural function unchanged. A conjunction of assignments describes such an intervention only when all occurrences of each targeted variable prescribe the same interpreted value. The model is **measurable** if every finite intervention, including the empty one, gives a well-defined joint distribution of the endogenous variables. When $\alpha$ denotes an intervention, the base event $[\alpha]\delta$ tests $\delta$ in its intervened model; probabilities of base events are taken under the exogenous law. Compare the [finite recursive model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md) and its [intervention on a set of nodes](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/do-set-2.md).

In the class $\mathcal M$, a model is recursive and measurable, each endogenous range $\operatorname{Val}(V)$ is a subset of the positive integers, and each $V$ has an interpretation $C_V\to\operatorname{Val}(V)$ of its constant symbols that is **onto** (closed world). Different symbols may name the same value. For $N\ge 1$, the subclass $\mathcal M_N$ requires $|\operatorname{Val}(V)|=N$ for every $V$. The class $\mathcal M_{\mathrm{fin}}=\bigcup_{N\ge1}\mathcal M_N$ allows $N$ to vary between models, not between variables of one model. This fixes cardinalities, not the positive integers serving as values.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Value symbols and intervention descriptions](probability-languages-with-value-variables.md)

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §§2.2.1–2.2.2, Definitions 1–6 and 10.
