# Forward addition and the antisymmetry defect of the natural direct effect

Let $a$ be the reference level of a treatment $X$ and $b$ the destination.
In a structural causal model on a probability space of units, let $Z_r$ and
$Y_r$ be the mediator and real outcome under treatment $r$. Write $Y_{r,z}$
for the outcome when the mediator is also set to $z$. In $Y_{r,Z_s}$ each
unit supplies its own mediator value under $s$. For $r,s\in\{a,b\}$ assume
that $Y_r$ and $Y_{r,Z_s}$ are integrable and that $Y_{r,Z_r}=Y_r$
(composition).

With the destination first, define the total, natural direct and natural
indirect effects by

$$
\begin{aligned}
T(r,s)&=E[Y_r]-E[Y_s],\\
D(r,s)&=E[Y_{r,Z_s}]-E[Y_s],\\
I(r,s)&=E[Y_{s,Z_r}]-E[Y_s].
\end{aligned}
$$

Thus $I(b,a)$ holds treatment at $a$. For $s\in\{a,b\}$ let
$C(s)=E[Y_{b,Z_s}-Y_{a,Z_s}]$ be the mean direct contrast at the natural
mediator setting under $s$. Then

$$
T(b,a)-D(b,a)-I(b,a)=-D(b,a)-D(a,b)=C(b)-C(a).
$$

The two forward effects add to the total effect if and only if
$D(b,a)=-D(a,b)$, or equivalently if and only if $C(b)=C(a)$.
These identities alone do not identify the effects from observed data.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Natural direct effect at a single unit](natural-direct-effect-at-a-single-unit.md)

## Proof depends on

- [Bochner integral of a difference](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)

## Expansion

Distinguish composition for nested responses constructed from structural
equations from the criterion for given integrable responses. A unit's
natural mediator value need not be a [fixed setting common to all units](average-controlled-direct-effect-at-a-fixed-setting.md).

## Remarks

The source's claims beyond the statement above.

Pearl's reverse identities (Theorem 3, (22)–(23)) pair each forward effect
with the other effect in the reverse direction. See the finite recursive
model identities for [the indirect effect minus the reverse direct effect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/te-eq-nie-sub-nde.md)
and [the direct effect minus the reverse indirect effect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/te-eq-nde-sub-nie.md).

Identification is a separate question. Pearl's experimental criteria
(§§3.4 and 3.6, (7) and (25)) concern conditional independence and
covariates $W$ that are descendants of neither $X$ nor $Z$. Observational
adjustment concerns the two component distributions in Theorem 2(ii)–(iii)
and the graphical test in Corollary 1. For the conditioning cells and
positivity assumptions in finite models, see [experimental identification](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nde-eq-do-formula.md)
and the mediation formulas for the [direct](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nde-eq-mediation-formula-nde.md)
and [indirect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nie-eq-mediation-formula-nie.md) effects.

## Related topics

In [finite recursive models](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/README.md), compare
[composition](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual-self.md)
and the [total](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/te.md),
[natural direct](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nde.md)
and [natural indirect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nie.md) effects.

## Sources

- The criterion is derived here. J. Pearl, [*Direct and Indirect Effects*](https://arxiv.org/abs/1301.2300v1), Proceedings of the Seventeenth Conference on Uncertainty in Artificial Intelligence (2001), pp. 411–420, §§3.3–3.5, Definitions 4–7, (5)–(6) and (19)–(21), for the effect conventions. Reverse identities: Theorem 3, (22)–(23). Identification: §§3.4 and 3.6, Theorems 1, 2 and 4, Corollary 1, (7)–(8), (17) and (25)–(27) (not read; unverified).
