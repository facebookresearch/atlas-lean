# When the two forward natural effects add to the total effect

Let $a$ be the reference level of a treatment $X$ and $b$ the destination.
In a structural causal model on a probability space of units, write $Z_r$
and $Y_r$ for the mediator and real outcome under $X$ set to $r$, and
$Y_{r,z}$ for the outcome when we also set the mediator to $z$. In
$Y_{r,Z_s}$ each unit supplies its own setting under $s$. Assume that
$Y_r$ and $Y_{r,Z_s}$ are integrable for $r,s\in\{a,b\}$ and that
$Y_{r,Z_r}=Y_r$ (composition).

Use Pearl's convention for the total, natural direct and natural indirect
effects, respectively. With the destination first, put

$$
\begin{aligned}
T(r,s)&=E[Y_r]-E[Y_s],\\
D(r,s)&=E[Y_{r,Z_s}]-E[Y_s],\\
I(r,s)&=E[Y_{s,Z_r}]-E[Y_s].
\end{aligned}
$$

In particular, $I(b,a)$ holds treatment at $a$. Compare the direct
contrasts at the two natural settings by writing

$$
C(s)=E\bigl[Y_{b,Z_s}-Y_{a,Z_s}\bigr].
$$

Then

$$
T(b,a)-D(b,a)-I(b,a)=C(b)-C(a).
$$

Thus $T(b,a)=D(b,a)+I(b,a)$ if and only if $D(b,a)=-D(a,b)$,
or equivalently if and only if $C(b)=C(a)$.

In particular, if $Y_{r,z}=g(r)+h(z)+\varepsilon$ for real-valued
functions $g,h$ and the same unit error $\varepsilon$ at every setting,
the two forward effects add to the total effect. For real treatment levels
and integrable real mediators, adding a single interaction term
$\beta r z$ with real coefficient $\beta$ to this equation gives instead

$$
C(b)-C(a)=\beta(b-a)E[Z_b-Z_a].
$$

Linearity in the coefficients alone therefore does not ensure additivity.

## Expansion

- Construct the nested responses from the structural equations and verify
  composition. Distinguish a fixed setting of the other parents from each
  unit's reference setting. The two reverse-effect identities in Pearl's
  Theorem 3 only need the finite means. For finite recursive models see
  the two linked identities below. Formalize the criterion for general
  integrable responses, including the shared error and interaction cases.
- In the additive linear model compare with the linked unit effects and
  the product of the treatment-to-mediator and mediator-to-outcome
  coefficients per unit change. Track the convention: the linked linear
  model defines its indirect contrast by subtracting the direct effect
  from the total, not by fixing treatment at the reference.
- Treat identification separately. For experimental identification from
  interventional distributions, specify the conditional independences
  (7) and (25), the covariates $W$ that are descendants of neither $X$
  nor $Z$, and positivity on the cells used. For observational adjustment
  identify both component distributions in Theorem 2(ii)–(iii), then
  address the adjustment formulas and the graphical test in Corollary 1.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Natural direct effect at a single unit](natural-direct-effect-at-a-single-unit.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Related topics

Fixed setting:

- [Average controlled direct effect at a fixed setting](average-controlled-direct-effect-at-a-fixed-setting.md)

Finite recursive models:

- [Natural direct and indirect effects](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/README.md)
- [Composition](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual-self.md)
- [Total effect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/te.md)
- [Average natural direct effect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nde.md)
- [Average natural indirect effect](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nie.md)
- [Total effect as NIE minus the reverse NDE](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/te-eq-nie-sub-nde.md)
- [Total effect as NDE minus the reverse NIE](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/te-eq-nde-sub-nie.md)

Additive linear model:

- [Additive linear mediation model](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/mediation-model.md)
- [Natural indirect effect](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/natural-indirect-effect.md)
- [Natural indirect effect in the linear mediation model](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/natural-indirect-effect-eq.md)
- [Total effect is the sum of natural direct and indirect effects](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/total-effect-eq-add.md)

Identification in finite models:

- [Experimental identification of the NDE](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nde-eq-do-formula.md)
- [Identification of the NDE by the mediation formula](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nde-eq-mediation-formula-nde.md)
- [Identification of the NIE by the mediation formula](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nie-eq-mediation-formula-nie.md)

## Sources

- The criterion, additive case and interaction calculation are derived here. J. Pearl, [*Direct and Indirect Effects*](https://arxiv.org/abs/1301.2300v1), Proceedings of the Seventeenth Conference on Uncertainty in Artificial Intelligence (2001), pp. 411–420, §§3.3–3.5, Definitions 4–7, (5)–(6) and (19)–(21), for the effect conventions. The reverse identities are Theorem 3, (22)–(23); see (24) for the linear case. Identification targets: §§3.4 and 3.6, Theorems 1, 2 and 4, Corollary 1, (7)–(8), (17) and (25)–(27).
