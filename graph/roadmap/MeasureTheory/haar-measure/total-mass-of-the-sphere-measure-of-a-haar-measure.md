# Total mass of the sphere measure of a Haar measure

Let $E$ be a finite-dimensional real normed space with its Borel σ-algebra, and let $\mu$ be an additive Haar measure
on $E$. Its sphere measure $\mu_{\mathbb S}$ is the measure on the unit sphere $\mathbb S = \{x \in E : \|x\| = 1\}$
that gives a measurable set $A \subseteq \mathbb S$ the mass $(\dim E)\, \mu(\{r x : 0 < r < 1,\ x \in A\})$. The
whole sphere has mass

$$
\mu_{\mathbb S}(\mathbb S) = (\dim E)\, \mu(\{x \in E : \|x\| < 1\}).
$$

For $E = \mathbb R^d$ with Lebesgue measure, the mass of the unit sphere is $d$ times the volume of the unit ball.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the result: [`MeasureTheory.Measure.toSphere_apply_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L88 "MeasureTheory.Measure.toSphere_apply_univ"), with the sphere measure [`MeasureTheory.Measure.toSphere`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L52 "MeasureTheory.Measure.toSphere") and its value on measurable sets, [`MeasureTheory.Measure.toSphere_apply'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L66 "MeasureTheory.Measure.toSphere_apply'").
