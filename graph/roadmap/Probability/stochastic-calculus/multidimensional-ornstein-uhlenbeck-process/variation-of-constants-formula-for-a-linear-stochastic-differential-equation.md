# Variation-of-constants formula for a linear stochastic differential equation

Let $A$, $B$, $w$ and $x_0$ be as in [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md), and let $x$ be a solution of $dx(t) = A x(t)\, dt + B\, dw(t)$, $x(0) = x_0$. Then for every $t \ge 0$, almost surely,

$$x(t) = e^{At} x_0 + \int_0^t e^{A(t-s)} B\, dw(s).$$

Here $e^{At}$ is the [matrix exponential](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md), and the stochastic integral is taken coordinate by coordinate: its $i$-th coordinate is

$$\sum_{j=1}^m \int_0^t \bigl(e^{A(t-s)} B\bigr)_{ij}\, dw_j(s),$$

a sum of [Itô integrals](../it-integral/ito-integral-2.md) of deterministic integrands against the coordinates $w_1, \dots, w_m$ of $w$. The page assumes that these integrals are taken for a filtration $(\mathcal F_t)_{t \ge 0}$ for which $w$ is an $(\mathcal F_t)$-[Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md): $w$ is adapted, and each increment $w(t) - w(s)$, $0 \le s \le t$, is independent of $\mathcal F_s$.

## Depends on

- [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Exponential of a complex square matrix](../../../Analysis/complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Itô integral process](../it-integral/ito-integral-2.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Forward uniqueness of the Duhamel solution](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/duhamel-s-formula/forward-duhamel-eq-on.md)
- [Operator and matrix exponentials agree](../../../LinearAlgebra/determinants-and-matrix-identities/exp-to-clm.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [The flow of a bounded linear operator solves the linear equation](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/has-deriv-at-linear-flow.md)
- [Derivative of a function into a product of normed spaces](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivative-of-a-function-into-a-product.md)
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [Wiener's integration by parts](../it-integral/ito-integral-deterministic-eq.md)
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Sources

- S. Särkkä and A. Solin, *Applied Stochastic Differential Equations*, IMS Textbooks, Cambridge University Press, 2019, read in the authors' PDF of 3 May 2019, <https://users.aalto.fi/ssarkka/pub/sde_book.pdf>, Section 4.3, equations (4.23)–(4.30) and the sentences around them, pp. 49–50, for a Brownian motion with diffusion matrix $Q$ (here $Q$ is the identity matrix), initial time $t_0$ (here $t_0 = 0$) and an initial value independent of the Brownian motion.
