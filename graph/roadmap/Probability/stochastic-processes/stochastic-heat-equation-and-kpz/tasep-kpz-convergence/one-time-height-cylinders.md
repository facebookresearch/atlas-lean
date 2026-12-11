# Convergence on one-time KPZ height cylinders

Let $h^\varepsilon$ be the 1:2:3 rescaled TASEP height with initial data depending on $\varepsilon>0$, using the upper semicontinuous piecewise-constant extension of §3.2, and let $h_0\in\mathrm{UC}$. Here $\mathrm{UC}$ consists of upper semicontinuous height functions on $\mathbb R$ with values in $[-\infty,\infty)$, bounded above by a linear envelope and not identically $-\infty$, with the local hypograph topology. Assume $h^\varepsilon(0,\cdot)$ converges to $h_0$ in this topology.

Fix $t>0$, distinct positions $x_1,\ldots,x_m\in\mathbb R$ and thresholds $a_1,\ldots,a_m\in\mathbb R$. Let $\mathfrak h$ be the KPZ fixed point started from $h_0$. Then

$$
\lim_{\varepsilon\downarrow0}\mathbb P\bigl(h^\varepsilon(t,x_j)\le a_j\text{ for all }j\bigr)=\mathbb P_{h_0}\bigl(\mathfrak h(t,x_j)\le a_j\text{ for all }j\bigr).
$$

The right side is the lower-cylinder Fredholm determinant in the definition of the KPZ fixed point.

## Depends on

- [The 1:2:3 rescaled TASEP height function](rescaled-tasep-height.md)
- [Upper semicontinuous profiles, UC](../uc.md)
- [Local hypograph convergence on UC](../locally-ucconverges.md)
- [KPZ fixed point](../kpz-fixed-point.md)
- [Lower height cylinder](../height-cylinder.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Right-finite TASEP Fredholm formula](right-finite-fredholm-formula.md)
- [Donsker’s invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Trace-class operators](../../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)

## Expansion

Link the initial-data cutoff (Definition 3.3 and Lemma 3.4), epigraph hitting-time convergence (Proposition 3.2), convergence of the scaled kernels (Lemma 3.5), the one-sided cylinder formula (Proposition 3.6), and trace-norm passage to general initial data (§3.4 and Appendices A–B).

## Sources

- K. Matetski, J. Quastel and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, [DOI](https://doi.org/10.4310/ACTA.2021.v227.n1.a3), [published PDF](https://par.nsf.gov/servlets/purl/10332314); §3.1, pp. 136–138 for the topology and cylinders, (3.1)–(3.4), pp. 135–136 for the scaling and initial data, §3.2, p. 140 for the piecewise-constant extension, Theorem 3.8 and (3.27), p. 147, and Definition 3.12 and (3.30), p. 149, for the same limiting cylinder determinant.
