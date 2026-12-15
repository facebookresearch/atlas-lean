# Weak convergence of probability measures on a Polish space

Let $X$ be a Polish space, that is, a [separable](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) topological space whose topology is induced by a complete metric, with its [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md). A sequence $(P_n)_{n \ge 1}$ of [probability measures](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $X$ *converges weakly* to a probability measure $P$ on $X$ if

$$\int_X f \, dP_n \to \int_X f \, dP \quad (n \to \infty)$$

for every bounded continuous function $f \colon X \to \mathbb{R}$.

## Remarks

The source defines: "In the weak topology, convergence of $P_1, P_2, \ldots$ to $P$ means that $\int f(x) \, \mathrm{d}P_n(x) \to \int f(x) \, \mathrm{d}P(x)$ (35) for any bounded, continuous function $f \colon \mathcal{X} \to \mathbb{R}$." and "We will therefore assume that $\mathcal{X}$ is a Polish space (that is, it should be a complete separable metric space), and we let $\mathcal{F}$ be the Borel σ-algebra." (van Erven and Harremoës, Section III.D, p. 12).

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- T. van Erven and P. Harremoës, "Rényi divergence and Kullback–Leibler divergence", *IEEE Transactions on Information Theory* 60 (2014) 3797–3820, read in arXiv:1206.2459v2 (24 April 2014), <https://arxiv.org/abs/1206.2459v2>: Section III.D, (35), p. 12.
