# The arcsine law as a beta law

As measures on $\mathbb{R}$, the [standard arcsine law](levy-arcsine-and-record-universality/arcsine-distribution.md)
and the [beta law](../../../distributions/continuous/beta-laws-and-order-statistics/beta-distribution/README.md)
with both shape parameters equal to $1/2$ coincide:

$$
\mu_{\mathrm{arcsin}} = \operatorname{Beta}(1/2,1/2).
$$

## Sources

- ATLAS, [`ProbabilityTheory.arcsineMeasure_eq_betaMeasure`](https://github.com/facebookresearch/atlas-lean/blob/3a2d6380ed21fc47500d20ab34cce90163d98eac/MathlibExt/Probability/Distributions/Arcsine.lean#L137-L141).
- Mathlib, [the beta density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Beta.lean#L51-L59) and [the corresponding measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Beta.lean#L131-L137).
