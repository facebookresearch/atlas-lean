# Limit theorem for the current status NPMLE

With current status data, where each subject is inspected once and only the event indicator is seen, the nonparametric maximum likelihood estimator of the distribution function converges pointwise at rate $n^{1/3}$ to a scaled Chernoff distribution.

**Theorem (Groeneboom–Wellner).** Let $T_1, \dots, T_n$ be i.i.d. event times with distribution function $F$ and $C_1, \dots, C_n$ i.i.d. inspection times with distribution function $G$, independent of the $T_i$, and observe $(C_i, \Delta_i)$ with $\Delta_i = \mathbf{1}\{T_i \le C_i\}$. Let $c_{(1)} < \dots < c_{(r)}$ be the distinct observed inspection times; the nonparametric maximum likelihood estimator is uniquely determined at these points as the isotonic regression of the indicators (grouping tied inspection times, weighted by their multiplicities), and we take $\hat F_n$ to be the right-continuous step function equal to it at each $c_{(j)}$, constant on $[c_{(j)}, c_{(j+1)})$, and $0$ before $c_{(1)}$. Let $t_0$ satisfy $0 < F(t_0) < 1$ and $0 < G(t_0) < 1$, with $F$ and $G$ continuously differentiable near $t_0$ and densities $f(t_0) > 0$, $g(t_0) > 0$. Then

$$
n^{1/3}\bigl(\hat F_n(t_0) - F(t_0)\bigr) \rightsquigarrow \Bigl( \frac{4 F(t_0)(1 - F(t_0)) f(t_0)}{g(t_0)} \Bigr)^{1/3} \mathbb{Z},
$$

where $\mathbb{Z} = \operatorname{argmax}_{t \in \mathbb{R}}\{W(t) - t^2\}$ for two-sided standard Brownian motion $W$ (Chernoff's distribution).

## Expansion

The node needs: the characterization of the isotonic regression as the left derivative of the greatest convex minorant of the cumulative sum diagram $\{(\mathbb{G}_n(c), n^{-1}\sum_{C_i \le c}\Delta_i)\}$; the switching relation turning $\hat F_n(t_0) \le a$ into a statement about the location of a minimizer, with a fixed choice of the largest minimizer; localization at rate $n^{-1/3}$ and weak convergence of the local process to Brownian motion with quadratic drift; the argmax continuous mapping theorem; and Brownian scaling to Chernoff's variable. Efficient estimation of smooth functionals of $F$ requires additional support, differentiability and information conditions (on the integrand and on $G$, since $F$ is identified only on the support of $G$) and belongs to a separate node.

## Depends on

- [Current status data](../../nonparametric-survival/survival-regression-and-large-sample-theory/identifiability-under-censoring/current-status.md)

## Proof depends on

- [Current status data](../../nonparametric-survival/survival-regression-and-large-sample-theory/identifiability-under-censoring/current-status.md)
- [Consistency of the Kaplan–Meier estimator at a grid time](../../nonparametric-survival/censored-data-and-the-kaplan-meier-estimator/consistency-of-the-kaplan-meier-estimator/ae-tendsto-km-survival.md)

## Sources

- P. Groeneboom and J. A. Wellner, "Information Bounds and Nonparametric Maximum Likelihood Estimation", *Birkhauser*, 1992, Part II, Theorem 5.1, <https://doi.org/10.1007/978-3-0348-8621-5>.
