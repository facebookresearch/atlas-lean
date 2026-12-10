# Three characterizations of the left-curtain coupling

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, and let $c(x, y) = h(y - x)$ with $h$ differentiable, $h'$ strictly convex, satisfying the sufficient integrability condition, with $C_M(\mu, \nu) < \infty$. For a martingale transport plan $\pi$ from $\mu$ to $\nu$ with second marginals $\nu^\pi_t$ of $\pi$ restricted to $]-\infty, t] \times \mathbb R$, the following are equivalent:

1. $\pi$ is [left-monotone](../left-curtain-martingale-coupling/left-monotone-martingale-transport-plan.md);
2. $\pi$ is optimal for $c$;
3. $\pi = \pi_{lc}$; equivalently, $\nu^\pi_t \preceq_C \nu^{\pi'}_t$ for every martingale transport plan $\pi'$ from $\mu$ to $\nu$ and every $t$.

## Depends on

- [The left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md)
- [Left-monotone martingale transport plans](../left-curtain-martingale-coupling/left-monotone-martingale-transport-plan.md)

## Proof depends on

- [Uniqueness of the left-monotone martingale coupling](../uniqueness-and-structure-of-the-left-curtain-coupling/uniqueness-of-the-left-monotone-coupling.md)
- [The left-curtain transport plan is left-monotone](../left-curtain-martingale-coupling/left-curtain-transport-plan-is-left-monotone.md)
- [The left-curtain coupling minimizes costs with strictly convex marginal cost](left-curtain-coupling-minimizes-strictly-convex-marginal-costs.md)
- [The shadow of a measure](../left-curtain-martingale-coupling/the-shadow-of-a-measure.md)
- [Potential functions of measures with finite first moment](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/potential-functions-of-measures.md)
- [Convex order, measure order and convergence through potential functions](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md)

## Proof

Statements 1 and 3 ($\pi = \pi_{lc}$) are equivalent by the uniqueness theorem and the left-monotonicity of $\pi_{lc}$; statements 2 and 3 by the theorem on strictly convex marginal costs. For the second form of 3: if $\pi = \pi_{lc}$, then $\nu^\pi_t$ is the shadow of $\mu|_{]-\infty, t]}$ in $\nu$, and for any $\pi'$ the measure $\nu^{\pi'}_t$ lies below $\nu$ and above $\mu|_{]-\infty, t]}$ in the convex order (Jensen's inequality for the conditional laws), so the shadow's minimality gives $\nu^\pi_t \preceq_C \nu^{\pi'}_t$. Conversely, if $\nu^\pi_t \preceq_C \nu^{\pi_{lc}}_t$ for all $t$, then also $\nu^{\pi_{lc}}_t \preceq_C \nu^\pi_t$, so the two have the same potential functions and coincide, and $\pi = \pi_{lc}$ by the characterization of the left-curtain plan.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.3, Theorem 1.9 ("a consequence of the other results stated above").
