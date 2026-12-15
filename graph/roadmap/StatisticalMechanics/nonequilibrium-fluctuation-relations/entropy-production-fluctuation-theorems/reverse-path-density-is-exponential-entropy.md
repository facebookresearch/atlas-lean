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
- [Path law of a finite continuous-time Markov chain with time-dependent rates](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/time-dependent-ctmc-path-law.md)
- [Lebesgue decomposition with respect to a positive measure: uniqueness](../../../MeasureTheory/not-yet-classified/lebesgue-decomposition-arbitrary/lebesgue-decomposition-unique.md)

## Proof outline

Write both path laws against the jump coordinates. By the [time-dependent path law](../../../Probability/markov-chains/finite-continuous-time-markov-chains/forward-kolmogorov-flows-of-time-dependent-rate/time-dependent-ctmc-path-law.md), a trajectory with jumps $(\tau_j, n_j)_{j \le N}$ has forward density $p_0(n_0)\prod_j r_{\lambda(\tau_j)}(n_{j-1}, n_j)\,e^{-\int_0^t R_\sigma(n(\sigma))\,\mathrm{d}\sigma}$, where $R_\sigma(n) = \sum_{m \ne n} r_{\lambda(\sigma)}(n, m)$ is the escape rate, and its reflection has the corresponding density under $\tilde P$ with the same escape integral, since reflection preserves the time spent in each state. The escape factors cancel in the ratio, the initial factors give $e^{-\Delta s}$ and the jump factors give $e^{-\Delta s_m}$, so $\tilde P = e^{-\Delta s_{\mathrm{tot}}} \cdot P$ on $\{p_0(n(0)) > 0\}$, with the remainder carried by $\{p_0(n(0)) = 0\}$, a $P$-null set. That exhibits a decomposition of $\tilde P$ into a part with a density against $P$ and a part singular to it, and uniqueness of the Lebesgue decomposition identifies the first with $\tilde P_{\mathrm{ac}}$, hence its density with $\mathrm{d}\tilde P_{\mathrm{ac}}/\mathrm{d}P$. Both measures are positive, so no signed-measure theorem is needed.

## Sources

- Y. Murashita, K. Funo and M. Ueda, Nonequilibrium equalities in absolutely irreversible processes, Phys. Rev. E 90 (2014), 042110, Sec. II and Eq. (8): the reference measure is decomposed by Lebesgue's theorem, the ratio of the absolutely continuous part to the forward measure is well defined and is what gives the entropy production, and on the singular part the ratio diverges. <https://arxiv.org/abs/1401.4494>
- U. Seifert, Entropy production along a stochastic trajectory and an integral fluctuation theorem, Phys. Rev. Lett. 95 (2005), 040602 (the path-probability ratio as the exponential of minus the total entropy production, in the absolutely continuous case). <https://arxiv.org/abs/cond-mat/0503686>
