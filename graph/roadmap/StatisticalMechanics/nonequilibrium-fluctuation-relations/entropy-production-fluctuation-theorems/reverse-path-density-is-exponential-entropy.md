# The reverse path density is the exponential of minus the total entropy production

With the [trajectory entropies](trajectory-entropies-of-a-driven-master-equation.md) of a driven master equation, write $P$ for the forward path law on the trajectory space $\Omega$ and $\tilde P$ for the reflected reverse path law. By the [Lebesgue decomposition](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md),

$$\tilde P = \tilde P_{\mathrm{ac}} + \tilde P_{\mathrm{s}}, \qquad \tilde P_{\mathrm{ac}} \ll P, \qquad \tilde P_{\mathrm{s}} \perp P.$$

**Claim.** $P$-almost surely,

$$\frac{d\tilde P_{\mathrm{ac}}}{dP} = e^{-\Delta s_{\mathrm{tot}}}.$$

The density is the Radon–Nikodym derivative of the absolutely continuous part alone; no reciprocal derivative $dP/d\tilde P$ is needed, and none need exist. The identification is where the physics enters: the ratio of reverse to forward path probability, trajectory by trajectory, is exactly the exponential of minus the total entropy production.

The decomposition is what makes the statement available without further hypotheses. Where $\tilde P$ has a singular part — trajectories the reverse process can produce but the forward process cannot — no ratio exists, and that mass is carried by $\tilde P_{\mathrm{s}}$ rather than by the density.

## Depends on

- [Trajectory entropies of a driven master equation](trajectory-entropies-of-a-driven-master-equation.md)
- [Lebesgue decomposition of a measure](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Mutually singular vector measures](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/mutually-singular-measures/mutually-singular.md)

## Proof depends on

- [Lebesgue decomposition of a measure](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Radon–Nikodym theorem for finite signed measures](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/with-density-rn-deriv-eq.md)

## Sources

- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110, Sec. II and Eq. (8): the reference measure is decomposed by Lebesgue's theorem, the ratio of the absolutely continuous part to the forward measure is well defined and is what gives the entropy production, and on the singular part the ratio diverges. <https://arxiv.org/abs/1401.4494>
- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602 (the path-probability ratio as the exponential of minus the total entropy production, in the absolutely continuous case). <https://arxiv.org/abs/cond-mat/0503686>
