# Associativity of the shadow

In the notation of the [shadow](the-shadow-of-a-measure.md), let $\gamma_1, \gamma_2, \nu \in \mathcal M$ with $\gamma_1 + \gamma_2 \preceq_E \nu$. Then $\gamma_2 \preceq_E \nu - S^\nu(\gamma_1)$ and

$$S^\nu(\gamma_1 + \gamma_2) = S^\nu(\gamma_1) + S^{\nu - S^\nu(\gamma_1)}(\gamma_2).$$

Consequently, for measures $\gamma_1, \gamma_2, \dots$ with $\mu_n = \gamma_1 + \dots + \gamma_n \preceq_E \nu$, the shadows $\nu_n = S^\nu(\mu_n)$ satisfy $\nu_0 = 0$ and $\nu_n - \nu_{n-1} = S^{\nu - \nu_{n-1}}(\gamma_n)$; and $S^\nu(\mu) \le S^\nu(\mu')$ whenever $\mu \le \mu' \preceq_E \nu$.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [The shadow of a measure plus an atom](shadow-of-a-measure-plus-an-atom.md)
- [Limits of shadows along increasing sequences](limits-of-shadows-along-increasing-sequences.md)
- [Approximating a measure from below in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/approximating-a-measure-from-below-in-the-convex-order.md)
- [The shadow of finitely many atoms is built atom by atom](shadow-of-finitely-many-atoms.md)
- [Convex order, measure order and convergence through potential functions](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md)
- [The extended convex order through a dominated measure](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md)

## Proof

*Finitely supported $\gamma_2 = \delta_1 + \dots + \delta_r$.* Put $\rho_0 = S^\nu(\gamma_1)$ and $\rho_j = S^\nu(\gamma_1 + \delta_1 + \dots + \delta_j)$. By [the measure-plus-atom lemma](shadow-of-a-measure-plus-an-atom.md), $\delta_j \preceq_E \nu - \rho_{j-1}$ and $\rho_j = \rho_{j-1} + S^{\nu - \rho_{j-1}}(\delta_j)$. With $\nu' = \nu - \rho_0$ and $\nu'_j = \rho_j - \rho_0$, this reads $\nu'_j = \nu'_{j-1} + S^{\nu' - \nu'_{j-1}}(\delta_j)$, which is the recurrence of [the atom-by-atom lemma](shadow-of-finitely-many-atoms.md) for the atoms $\delta_j$ in $\nu'$ (the condition $\delta_1 + \dots + \delta_j \preceq_E \nu'$ holds because $\delta_1 + \dots + \delta_j \preceq_C \nu'_j \le \nu'$, by induction). So $\nu'_r = S^{\nu'}(\gamma_2)$, that is,

$$S^\nu(\gamma_1 + \gamma_2) = S^\nu(\gamma_1) + S^{\nu - S^\nu(\gamma_1)}(\gamma_2).$$

*General $\gamma_2$.* Take $\gamma_2^{(n)}$ finitely supported, increasing in the convex order, $\gamma_2^{(n)} \preceq_C \gamma_2$, converging to $\gamma_2$ in $\mathcal M$ ([approximation lemma](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/approximating-a-measure-from-below-in-the-convex-order.md)). Since $\gamma_1 + \gamma_2^{(n)}$ increases in the convex order below $\gamma_1 + \gamma_2 \preceq_E \nu$, [the limit proposition](limits-of-shadows-along-increasing-sequences.md) gives $S^\nu(\gamma_1 + \gamma_2^{(n)}) \to S^\nu(\gamma_1 + \gamma_2)$, so by the finite case $\sigma_n = S^{\nu'}(\gamma_2^{(n)})$ converges in $\mathcal M$ to $\sigma = S^\nu(\gamma_1 + \gamma_2) - S^\nu(\gamma_1)$, with $\nu' = \nu - S^\nu(\gamma_1)$. As limits, $\sigma \le \nu'$ and, by part 3 of the [potential-function criteria](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md) applied to $u_{\gamma_2^{(n)}} \le u_{\sigma_n}$, $\gamma_2 \preceq_C \sigma$; hence $\gamma_2 \preceq_E \nu'$ by the [dominated-measure proposition](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/extended-convex-order-through-a-dominated-measure.md). Now the limit proposition in $\nu'$ gives $\sigma_n \to S^{\nu'}(\gamma_2)$, so $\sigma = S^{\nu'}(\gamma_2)$.

*Consequences.* The recurrence for $\nu_n = S^\nu(\gamma_1 + \dots + \gamma_n)$ follows by applying the identity to $\gamma_1 + \dots + \gamma_{n-1}$ and $\gamma_n$. If $\mu \le \mu' \preceq_E \nu$, the identity with $\gamma_1 = \mu$ and $\gamma_2 = \mu' - \mu$ gives

$$S^\nu(\mu') = S^\nu(\mu) + S^{\nu - S^\nu(\mu)}(\mu' - \mu) \ge S^\nu(\mu).$$

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Theorem 4.8 and its proof, Proposition 4.17 with its proof, and the remark before Theorem 4.18.
