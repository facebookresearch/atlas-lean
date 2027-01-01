# Natural direct effect at a single unit

Fix a unit $u$ in a causal model with treatment $X$, intermediate
variables $Z$ and real response $Y$. For each treatment level $r$ let
$Z_r(u)$ and $Y_r(u)$ be the values under the intervention setting $X$
to $r$. Let $Y_{r,z}(u)$ be the response when the intervention also sets
$Z$ to $z$. Take these values as given.

For reference level $a$, the change to $b$ has a **natural direct effect**
at $u$ if

$$
Y_{b,Z_a(u)}(u)\ne Y_a(u).
$$

Its signed size on the difference scale is $Y_{b,Z_a(u)}(u)-Y_a(u)$.
The setting in the first response comes from this same unit under $a$,
rather than from a prescription common to all units. At the level of the
variable, $X$ has a natural direct effect on $Y$ at $u$ if there exist
levels $a,b$ satisfying the inequality.

## Depends on

None.

## Proof depends on

None.

## Related topics

Contrast with a prescribed setting:

- [Average controlled direct effect at a fixed setting](average-controlled-direct-effect-at-a-fixed-setting.md)

Finite recursive and additive linear models:

- [The unit-level counterfactual](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/counterfactual.md)
- [Nested counterfactual](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/nested-counterfactual.md)
- [Natural direct effect](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/natural-direct-effect.md)
- [Natural direct effect in the linear mediation model](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/natural-direct-effect-eq.md)

## Sources

- J. Pearl, [*Direct and Indirect Effects*](https://arxiv.org/abs/1301.2300v1), Proceedings of the Seventeenth Conference on Uncertainty in Artificial Intelligence (2001), pp. 411–420, §2.2 and §§3.1, 3.3, Definition 4, (4)–(5) and the variable-level criterion after (4).
