# The mean total entropy production is at least minus the log of the absolutely continuous mass

With the [trajectory entropies](trajectory-entropies-of-a-driven-master-equation.md) of a driven master equation and the reflected reverse path law decomposed as $\tilde P = \tilde P_{\mathrm{ac}} + \tilde P_{\mathrm{s}}$, and with $\Delta s_{\mathrm{tot}}$ integrable, $E_P\bigl[\lvert\Delta s_{\mathrm{tot}}\rvert\bigr] < \infty$,

$$E_P[\Delta s_{\mathrm{tot}}] \ \ge\ -\ln \tilde P_{\mathrm{ac}}(\Omega) \ =\ -\ln(1 - \lambda_S) \ \ge\ 0,$$

so in particular $E_P[\Delta s_{\mathrm{tot}}] \ge 0$: the mean total entropy production is non-negative, and absolute irreversibility only raises the bound.

## Depends on

- [Trajectory entropies of a driven master equation](trajectory-entropies-of-a-driven-master-equation.md)
- [Integral fluctuation theorem for total entropy production](integral-fluctuation-theorem-with-absolute-irreversibility.md)
- [Lebesgue decomposition of a measure](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)

## Proof depends on

- [Integral fluctuation theorem for total entropy production](integral-fluctuation-theorem-with-absolute-irreversibility.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Proof outline

The integrability hypothesis is what the Jensen page requires of its random variable; the exponential is convex, so Jensen's inequality gives $E_P[e^{-\Delta s_{\mathrm{tot}}}] \ge e^{-E_P[\Delta s_{\mathrm{tot}}]}$. The [integral fluctuation theorem](integral-fluctuation-theorem-with-absolute-irreversibility.md) evaluates the left-hand side as $\tilde P_{\mathrm{ac}}(\Omega) = 1 - \lambda_S$, and taking logarithms and negating turns the inequality into the stated bound. Since $\tilde P_{\mathrm{ac}}(\Omega) \le 1$, its negative logarithm is non-negative, which gives the second inequality and hence the second law in this setting.

## Sources

- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110, Eq. (14): the generalized second-law inequality with the absolutely irreversible correction. <https://arxiv.org/abs/1401.4494>
