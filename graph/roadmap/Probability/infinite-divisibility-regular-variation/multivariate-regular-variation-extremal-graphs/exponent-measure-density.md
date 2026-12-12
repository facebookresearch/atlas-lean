# Exponent measure density and its marginals

When the exponent measure $\Lambda$ of a multivariate Pareto distribution has a Lebesgue density $\lambda$, the multivariate Pareto vector has density $\lambda / \Lambda(\mathcal{L})$ on $\mathcal{L}$, and integrating out coordinates gives the marginal densities $\lambda_I$.

Let $d \ge 2$, $V = \{1, \dots, d\}$, $E = [0,\infty)^d \setminus \{0\}$ and $\mathcal{L} = \{y \in E : \|y\|_\infty > 1\}$. Let $\Lambda$ be the exponent measure on $E$ of a multivariate Pareto vector $Y$, as in [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md), so that $\mathbb{P}(Y \in A) = \Lambda(A) / \Lambda(\mathcal{L})$ for every Borel set $A \subseteq \mathcal{L}$. Suppose that $\Lambda$ is absolutely continuous with respect to Lebesgue measure on $[0, \infty)^d \setminus \{0\}$; in particular, $\Lambda$ puts no mass on the lower-dimensional faces of $[0, \infty)^d$.

- The **exponent measure density** is a Radon–Nikodym derivative $\lambda:E\to[0,\infty]$ of $\Lambda$ with respect to Lebesgue measure: $\Lambda(A) = \int_A \lambda(y) \, dy$ for every Borel set $A \subseteq E$.
- For a nonempty set $I \subseteq V$, write $E_I = [0,\infty)^{|I|} \setminus \{0\}$, $y_I = (y_i)_{i \in I}$ and $y_{\setminus I} = (y_j)_{j \in V \setminus I}$. The **marginal** of $\lambda$ on the coordinates in $I$ is the function on $E_I$ with values in $[0, \infty]$,

    $$
    \lambda_I(y_I) = \int_{[0, \infty)^{d - |I|}} \lambda(y) \, dy_{\setminus I},
    $$

    and $\lambda_V = \lambda$.
- A version of the density of $Y$ on $\mathcal{L}$ is $\lambda / \Lambda(\mathcal{L})$. The normalising constant $\Lambda(\mathcal{L})$ is the $d$-variate extremal coefficient.

**Pointwise convention.** When a positive continuous density $f_Y$ is specified on $\mathcal{L}$, use the continuous exponent measure density $\lambda$ on $E$ that satisfies $\lambda(ty) = t^{-(d+1)}\lambda(y)$ for every $t>0$ and $y\in E$, with $\lambda(y)=\Lambda(\mathcal{L}) f_Y(y)$ on $\mathcal{L}$. The corresponding pointwise marginals $\lambda_I$ are the integrals of this same representative in the display above.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Integrating against a Radon–Nikodym derivative](../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 2.2, p. 4 (the density $\lambda$, the homogeneous convention (L1), and the marginals (5)) and p. 5 (the exclusion of mass on lower-dimensional faces and the pointwise choice $f_Y = \lambda / \Lambda(\mathbf{1})$ on $\mathcal{L}$, where $\Lambda(\mathbf{1}) = \Lambda(\mathcal{L})$).
