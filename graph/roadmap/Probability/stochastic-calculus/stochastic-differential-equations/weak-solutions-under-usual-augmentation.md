# Weak solutions persist under the usual augmentation

Let $(X,B)$ be a [weak solution of a scalar Itô equation](weak-solution-of-a-scalar-ito-equation.md) with Borel coefficients $b,\sigma:\mathbb R\to\mathbb R$ on $(\Omega,\mathcal A,P,(\mathcal F_t)_{t\ge0})$. Let $\mathcal N$ consist of all subsets of $P$-null sets in $\mathcal A$. On the completion $(\Omega,\overline{\mathcal A},\overline P)$ put

$$
\mathcal F^{\mathrm{aug}}_t=\bigcap_{u>t}\sigma(\mathcal F_u\cup\mathcal N),\qquad t\ge0.
$$

Then $(X,B)$ is a weak solution of the same equation on $(\Omega,\overline{\mathcal A},\overline P,(\mathcal F^{\mathrm{aug}}_t)_{t\ge0})$.

## Depends on

- [Weak solution of a scalar Itô equation](weak-solution-of-a-scalar-ito-equation.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Usual augmentation of a filtration](../../martingales/stopping-times-and-martingale-problems/martingales-and-martingale-problems-are-preserve.md)
- [Brownian motion relative to a filtration](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Localized Itô integral and integrals up to stopping times](../it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)

## Proof depends on

- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md)
- [Density of elementary integrands](../it-integral/is-ito-approximable-of-is-progressive.md)
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md)

## Sources

- E. Theewis, *The Yamada–Watanabe–Engelbert theorem for SPDEs in Banach spaces*, Electronic Journal of Probability (2026). Numbering follows [arXiv:2502.00189v4](https://arxiv.org/abs/2502.00189v4), notation on p. 4, Definition 2.5 with conditions (1) and (4), Remark 3.2 (p. 17) and Lemma B.1 (pp. 35–36), specialized to a real state and real Brownian noise on $[0,\infty)$.
