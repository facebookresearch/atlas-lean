# Martingale transport plans from finitely many atoms

In the notation of the page on [convex order for finite measures](convex-order-of-finite-measures.md), let $\mu = \sum_{i=1}^n \alpha_i \delta_{x_i}$ with $\alpha_i > 0$, and let $\mu \preceq_C \nu$. Then $\Pi_M(\mu, \nu)$ is nonempty.

## Depends on

- [Convex order and martingale transport plans for finite measures](convex-order-of-finite-measures.md)

## Proof depends on

- [Splitting off an atom in the convex order](splitting-off-an-atom-in-the-convex-order.md)
- [Elementary relations in the convex order](elementary-relations-in-the-convex-order.md)

## Proof

By induction on $n$. Splitting off $\delta_1 = \alpha_1 \delta_{x_1}$ gives $\nu = \hat\nu_1 + \tilde\nu$ with $\delta_1 \preceq_C \hat\nu_1$ and $\sum_{i \ge 2} \alpha_i \delta_{x_i} \preceq_C \tilde\nu$; for $n = 1$ there is nothing left to split. Since $\hat\nu_1$ has mass $\alpha_1$ and barycenter $x_1$, the product $\pi_1 = \delta_{x_1} \otimes \hat\nu_1$ lies in $\Pi_M(\delta_1, \hat\nu_1)$: its marginals are $\delta_1$ and $\hat\nu_1$, and

$$\int \rho(x)(y - x)\,d\pi_1 = \rho(x_1) \int (y - x_1)\,d\hat\nu_1(y) = 0.$$

By induction $\Pi_M(\sum_{i \ge 2} \alpha_i \delta_{x_i}, \tilde\nu)$ contains some $\tilde\pi$, and $\pi_1 + \tilde\pi \in \Pi_M(\mu, \nu)$, because marginals and the defining identity are additive.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 2.3, Proposition 2.7 and its proof.
