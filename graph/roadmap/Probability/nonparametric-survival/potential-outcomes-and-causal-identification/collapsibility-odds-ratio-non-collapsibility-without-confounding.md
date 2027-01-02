# Collapsibility of effect measures without confounding

A measure of association of $X$ and $Y$ is strictly collapsible across $Z$ if it is constant across the strata of $Z$ and this constant equals its value in the marginal table; collapsibility depends on the chosen measure, and a constant conditional odds ratio can differ from the marginal odds ratio (Greenland, Robins and Pearl 1999, Section 4 and Table 1). For a generalized linear regression of $Y$ on $X$ and $Z$, marginal independence of the regressors $X$ and $Z$ (the two exposure groups have the same distribution of $Z$) ensures collapsibility of the coefficient of $X$ over $Z$ only when the link is the identity or the logarithm (Gail, Wieand and Piantadosi; Gail; as stated by Greenland, Robins and Pearl). For binary $Y$ this is elementary: if $X \perp Z$ and the conditional risk difference (or risk ratio) of $X$ is the same in every stratum of $Z$, then averaging the stratum risks over the common law of $Z$ in both exposure groups gives the same marginal risk difference (or risk ratio), while the odds ratio, whose link is the logit, is not collapsible in general. Balance of $Z$ alone does not establish the absence of confounding; but when the exposure $X$ is randomized, independently of $Z$ and of the potential outcomes, there is no confounding and the odds ratio can still be non-collapsible, so non-collapsibility of the odds ratio is distinct from confounding (Greenland, Robins and Pearl 1999, Section 4, which compares the reference risk with the counterfactual risk of the target).

## Depends on

- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Odds](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/odds.md)
- [Observed outcome from potential outcomes](observed.md)

## Proof depends on

- [Constant mean differences and mean ratios collapse over an independent covariate](constant-mean-differences-and-ratios-collapse.md): the risk difference and the risk ratio
- [A constant odds ratio is strictly attenuated by averaging](strict-attenuation-of-a-constant-odds-ratio.md): the odds ratio, for a covariate with any law
- [Noncollapsibility of the odds ratio](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/marginal-odds-ratio-strictly-between.md): the odds ratio in two strata
- [Random assignment, treated arm](../../causal-inference/random-assignment-identifies-the-average-treatme/integral-observed-cond-treated-of-indep.md): the mean of the exposed group under a randomized exposure
- [Random assignment, control arm](../../causal-inference/random-assignment-identifies-the-average-treatme/integral-observed-cond-control-of-indep.md): the mean of the unexposed group under a randomized exposure

## Related topics

- [Constant risk differences and risk ratios collapse](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/risk-difference-risk-ratio-collapse.md): the case of two strata

## Expansion

1. The model: the joint law of $(X, Z, Y)$ with $X \perp Z$, and the conditional and marginal effect measures.
2. Non-collapsibility of the odds ratio: an explicit two-stratum example with $X \perp Z$.
3. The distinction between non-collapsibility and confounding under randomized exposure, with the counterfactual definitions and the Table 2 example of the source.

## Sources

- S. Greenland, J. M. Robins and J. Pearl, Confounding and collapsibility in causal inference, Statist. Sci. 14 (1999), 29–46, Section 4 and Table 1. <https://doi.org/10.1214/ss/1009211805>
