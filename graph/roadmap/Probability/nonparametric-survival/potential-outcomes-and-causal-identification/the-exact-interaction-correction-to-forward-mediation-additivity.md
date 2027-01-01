# The exact interaction correction to forward mediation additivity

In a structural causal model on a probability space of units, let $a$ be
the reference treatment level and $b$ the destination. Write $Z_r,Y_r$
for the mediator and real outcome under treatment $r$, and $Y_{r,z}$ for
the outcome when the mediator is also set to $z$. For $r,s\in\{a,b\}$,
assume that $Y_r$ and $Y_{r,Z_s}$ are integrable and $Y_{r,Z_r}=Y_r$.
Each unit supplies its own value of $Z_s$.

The total effect and the two forward natural effects are

$$
\begin{aligned}
T(b,a)&=E[Y_b]-E[Y_a],\\
D(b,a)&=E[Y_{b,Z_a}]-E[Y_a],\\
I(b,a)&=E[Y_{a,Z_b}]-E[Y_a].
\end{aligned}
$$

Let $g$ and $h$ be real-valued functions of the treatment and mediator,
respectively, and let $\varepsilon$ be a real error that can vary across
units but is the same at every setting for each unit. Each of the two
models below specifies the response pointwise for every unit, treatment
$r\in\{a,b\}$ and mediator setting $z$. If

$$
Y_{r,z}=g(r)+h(z)+\varepsilon,
$$

then $T(b,a)=D(b,a)+I(b,a)$. The mediator need not be real-valued.

For real treatment levels, integrable real mediators $Z_a,Z_b$ and a real
coefficient $\beta$, suppose instead that

$$
Y_{r,z}=g(r)+h(z)+\beta r z+\varepsilon.
$$

Then the exact discrepancy is

$$
T(b,a)-D(b,a)-I(b,a)=\beta(b-a)E[Z_b-Z_a].
$$

Equal mediator means suffice for additivity, without equality of the
mediators almost surely. Linearity in the coefficients alone does not
ensure additivity. Neither model requires separate integrability of
$h(Z_s)$ and $\varepsilon$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Natural direct effect at a single unit](natural-direct-effect-at-a-single-unit.md)

## Proof depends on

- [Forward addition and the antisymmetry defect of the natural direct effect](forward-addition-and-the-antisymmetry-defect-of-the-natural-direct-effect.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Bochner integral of a difference](../../../Analysis/harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integrating-a-difference.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Expansion

Distinguish the direct contrast for a single unit at its natural mediator
value from its population mean, both with and without the interaction.

## Remarks

The source's claims beyond the statement above.

For the linear case in Pearl (24), compare the [additive linear mediation model](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/mediation-model.md).
Its [unit indirect effect](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/natural-indirect-effect.md)
in the [total-effect decomposition](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/total-effect-eq-add.md)
is total minus direct, whereas $I(b,a)$ holds treatment at $a$. See the
[product of the two path coefficients per unit treatment change](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/natural-indirect-effect-eq.md).

## Sources

- The additive case and interaction correction are derived here. J. Pearl, [*Direct and Indirect Effects*](https://arxiv.org/abs/1301.2300v1), Proceedings of the Seventeenth Conference on Uncertainty in Artificial Intelligence (2001), pp. 411–420, §§3.3–3.5, Definitions 4–7, (5)–(6) and (19)–(21), for the effect conventions, and (24) for the linear case (not read; unverified).
