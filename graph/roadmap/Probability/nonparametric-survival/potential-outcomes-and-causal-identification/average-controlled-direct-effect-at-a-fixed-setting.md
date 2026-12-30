# Average controlled direct effect at a fixed setting

Let $X$ be a treatment and $Y$ a real response in a probabilistic causal
model. Write $Z$ for the tuple of parents of $Y$ other than $X$. Fix a
joint setting $z$ of this tuple. For treatment levels $a$ and $b$, take
as data the response functions $Y_{a,z}$ and $Y_{b,z}$ on the probability
space of units. At unit $u$, $Y_{r,z}(u)$ is the response when we set
$X$ to $r$ and $Z$ to $z$.

For the change from $a$ to $b$, the controlled direct effect at $u$ on
the difference scale is $Y_{b,z}(u)-Y_{a,z}(u)$. If this difference is
integrable, the **average controlled direct effect** is

$$
\mathrm{CDE}_z(b,a)=E\bigl[Y_{b,z}-Y_{a,z}\bigr].
$$

The expectation averages over units. The setting $z$ is the same in both
responses and for every unit.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Related topics

Finite graph and intervention conventions:

- [Parents of a vertex in a finite digraph](../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/parents-of.md)
- [Finite recursive structural causal model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)
- [Two-node counterfactual](../../../ComputerScience/machine-learning/probabilistic-graphical-models/natural-direct-and-indirect-effects/counterfactual.md)

Additive linear case:

- [Controlled direct effect](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/controlled-direct-effect.md)
- [Controlled direct effect in the linear mediation model](../../../ComputerScience/machine-learning/causal-inference/mediation-effects-in-the-additive-linear-mediati/controlled-direct-effect-eq.md)

## Sources

- J. Pearl, [*Direct and Indirect Effects*](https://arxiv.org/abs/1301.2300v1), Proceedings of the Seventeenth Conference on Uncertainty in Artificial Intelligence (2001), pp. 411–420, §§3.1–3.2, Definitions 2 and 3, (2)–(3).
