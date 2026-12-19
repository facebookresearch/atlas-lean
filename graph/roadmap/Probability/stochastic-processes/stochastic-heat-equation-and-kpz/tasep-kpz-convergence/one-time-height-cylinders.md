# Convergence on one-time KPZ height cylinders

Let $h^\varepsilon$ be the 1:2:3 rescaled TASEP height with initial data and height offset depending on $\varepsilon>0$, using the upper semicontinuous piecewise-constant extension of §3.2, and let $h_0\in\mathrm{UC}$. Here $\mathrm{UC}$ consists of upper semicontinuous height functions on $\mathbb R$ with values in $[-\infty,\infty)$, bounded above by a linear envelope and not identically $-\infty$, with the local hypograph topology. Assume $h^\varepsilon(0,\cdot)$ converges to $h_0$ in this topology.

Fix $t>0$, distinct positions $x_1,\ldots,x_m\in\mathbb R$ and thresholds $a_1,\ldots,a_m\in\mathbb R$. Let $\mathfrak h$ be the KPZ fixed point started from $h_0$. Write $K^{\mathrm{hypo}(h_0)}_{t,\mathrm{ext}}$ for the extended Brownian scattering kernel in (3.26) and let $\chi_a$ multiply by $\mathbf 1_{u>a_j}$ at $(x_j,u)$. Then

$$
\lim_{\varepsilon\downarrow0}\mathbb P\bigl(h^\varepsilon(t,x_j)\le a_j\text{ for all }j\bigr)
=\mathbb P_{h_0}\bigl(\mathfrak h(t,x_j)\le a_j\text{ for all }j\bigr)
=\det\bigl(I-\chi_a K^{\mathrm{hypo}(h_0)}_{t,\mathrm{ext}}\chi_a\bigr)_{L^2(\{x_1,\ldots,x_m\}\times\mathbb R)}.
$$

The last expression is the MQR probability of the lower height cylinder, with counting measure on the finite set of positions and Lebesgue measure in the height coordinate.

## Depends on

- [The 1:2:3 rescaled TASEP height function](rescaled-tasep-height.md)
- [Upper semicontinuous profiles, UC](../uc.md)
- [Local hypograph convergence on UC](../locally-ucconverges.md)
- [KPZ fixed point](../kpz-fixed-point.md)
- [Lower height cylinder](../height-cylinder.md)
- [MQR lower-cylinder probability](../mqr-probability.md)
- [Extended Brownian scattering kernel](../extended-scattering-kernel.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Measurable characteristic function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Right-finite TASEP Fredholm formula](right-finite-fredholm-formula.md)
- [Donsker’s invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Trace-class operators](../../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)

## Expansion

Link the initial-data cutoff (Definition 3.3 and Lemma 3.4), epigraph hitting-time convergence (Proposition 3.2), convergence of the scaled kernels (Lemma 3.5), the one-sided cylinder formula (Proposition 3.6), and trace-norm passage to general initial data (§3.4 and Appendices A–B).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §3.1, pp. 136–138 for the topology and cylinders, (3.1)–(3.4), pp. 135–136 for the scaling and initial data, the label convention, (3.3), p. 136; the shifted initial profiles in §3.5, p. 148; §3.2, p. 140 for the piecewise-constant height extension; (3.26)–(3.27), pp. 146–147, for the extended kernel and Theorem 3.8; and Definition 3.12 and (3.30), p. 149, for the same limiting cylinder determinant.
