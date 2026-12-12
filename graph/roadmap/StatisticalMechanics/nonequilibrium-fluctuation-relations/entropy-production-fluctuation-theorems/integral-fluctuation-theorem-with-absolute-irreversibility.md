# Integral fluctuation theorem for total entropy production

For a driven master equation on a finite state space with a reversible transition graph, the exponential of minus the total entropy production has expectation at most one, with a defect exactly equal to the absolutely irreversible mass of the reversed process.

With the [trajectory entropies](trajectory-entropies-of-a-driven-master-equation.md) and the reflected reverse path law $\tilde P = \tilde P_{\mathrm{ac}} + \tilde P_{\mathrm{s}}$ of the [Lebesgue decomposition](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md), for every driving over a finite time interval

$$E_P\bigl[e^{-\Delta s_{\mathrm{tot}}}\bigr] = \int_\Omega \frac{d\tilde P_{\mathrm{ac}}}{dP}\, dP = \tilde P_{\mathrm{ac}}(\Omega) = 1 - \lambda_S \le 1, \qquad \lambda_S = \tilde P_{\mathrm{s}}(\Omega).$$

Equality, Seifert's integral fluctuation theorem $E[e^{-\Delta s_{\mathrm{tot}}}] = 1$, holds exactly when $\tilde P \ll P$, for example when $p_0$ charges every state.

The defect can be positive. For two states $0$ and $1$ with rate $1$ in each direction, $p_0 = (1, 0)$ and $t = (\ln 2)/2$, one gets $p(\cdot, t) = (3/4, 1/4)$ and $\Delta s_m = 0$; the reflected reverse paths that start in state $1$ are excluded by $P$, and $E[e^{-\Delta s_{\mathrm{tot}}}] = \tilde P_{\mathrm{ac}}(\Omega) = 5/8$.

## Depends on

- [Trajectory entropies of a driven master equation](trajectory-entropies-of-a-driven-master-equation.md)
- [Lebesgue decomposition of a measure](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)

## Proof depends on

- [The reverse path density is the exponential of minus the total entropy production](reverse-path-density-is-exponential-entropy.md)
- [Lebesgue decomposition of a measure](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Radon–Nikodym theorem for finite signed measures](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)
- [Mutually singular vector measures](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md)

## Proof outline

Integrating the density gives the result in one line. By the [path-density identity](reverse-path-density-is-exponential-entropy.md) the integrand $e^{-\Delta s_{\mathrm{tot}}}$ is $P$-almost surely the Radon–Nikodym derivative $d\tilde P_{\mathrm{ac}}/dP$, so its $P$-integral over $\Omega$ is the total mass $\tilde P_{\mathrm{ac}}(\Omega)$. Since $\tilde P$ is a probability measure and the two parts of its decomposition are non-negative, that mass is $1 - \tilde P_{\mathrm{s}}(\Omega) \le 1$. Equality holds exactly when the singular part has no mass, which for a decomposition into an absolutely continuous and a mutually singular part is exactly $\tilde P \ll P$.

## Remarks

The two-state defect is a calculation with the stated numbers, not an appeal to the source: with symmetric unit rates the law at time $t$ is $\big(\tfrac12(1 + e^{-2t}), \tfrac12(1 - e^{-2t})\big)$, which at $t = (\ln 2)/2$ is $(3/4, 1/4)$.

## Sources

- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602 (the equality $E[e^{-\Delta s_{\mathrm{tot}}}] = 1$ for arbitrary initial conditions and arbitrary time-dependent driving over a finite time interval). <https://arxiv.org/abs/cond-mat/0503686>
- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110, Eqs. (8), (12) and (13), and Eq. (21) for the total entropy production: the singular-mass correction $1 - \lambda_S$ and the identification of absolute irreversibility with the singular part of the reference measure. <https://arxiv.org/abs/1401.4494>
