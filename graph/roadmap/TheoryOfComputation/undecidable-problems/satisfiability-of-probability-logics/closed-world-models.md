# Closed-world models for probability logic with summation

A model for the [probability and causal languages](probability-and-causal-languages-with-summation.md) assigns each endogenous variable $V$ a nonempty range $D_V\subseteq\{1,2,\ldots\}$. The interpretations of the constants of $V$ form a surjection onto $D_V$. Different constants may name the same value, and a named value need not have positive probability.

The model has a probability measure on the joint settings of its exogenous variables. For each $V$ a structural function gives a value in $D_V$ from the exogenous setting and the other endogenous values. The functions are recursive: there is a well-order of the endogenous variables in which each function depends only on earlier endogenous values and the exogenous setting.

An intervention assigns values to a set of endogenous variables and replaces their functions by the corresponding constant functions, leaving the rest unchanged. The model must be measurable: the joint law of the endogenous variables is defined after every finite intervention, including the empty one. A causal event uses the same exogenous setting for all its interventions.

Write $\mathcal M$ for this class of models. For each positive integer $N$, let $\mathcal M_N$ consist of the models in $\mathcal M$ with $|D_V|=N$ for **every** $V$. The class $\mathcal M_{\mathrm{fin}}$ is $\bigcup_{N\ge 1}\mathcal M_N$. The sets of positive integers themselves need not coincide.

## Depends on

- [Probability and causal languages with summation](probability-and-causal-languages-with-summation.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Sources

- D. Ibeling, T. Icard and M. Mossé, “On probabilistic and causal reasoning with summation operators”, *Journal of Logic and Computation* 35 (2025), no. 8, exae068; read in [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §2.2, Definitions 1–6 and 10 and Example 3.
