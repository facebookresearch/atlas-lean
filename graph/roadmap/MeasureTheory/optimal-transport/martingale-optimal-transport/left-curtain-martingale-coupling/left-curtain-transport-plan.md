# The left-curtain transport plan

Let $\mu, \nu$ be probability measures with finite first moment and $\mu \preceq_C \nu$. There is a unique probability measure $\pi_{lc}$ on $\mathbb R \times \mathbb R$ such that for every $x \in \mathbb R$ the restriction of $\pi_{lc}$ to $]-\infty, x] \times \mathbb R$ has first marginal $\mu|_{]-\infty, x]}$ and second marginal the [shadow](the-shadow-of-a-measure.md) $S^\nu(\mu|_{]-\infty, x]})$. It is a martingale transport plan from $\mu$ to $\nu$, the *left-curtain transport plan*. If $\mu = \sum_{i=1}^n \alpha_i \delta_{x_i}$ with $x_1 \le \dots \le x_n$, then

$$\pi_{lc} = \sum_{i=1}^n \delta_{x_i} \otimes S^{\nu - \nu_{i-1}}(\alpha_i \delta_{x_i})$$

with $\nu_i = S^\nu(\alpha_1 \delta_{x_1} + \dots + \alpha_i \delta_{x_i})$.

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)
- [Martingale transport plans](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/martingale-transport-plans.md)

## Proof depends on

- [Associativity of the shadow](associativity-of-the-shadow.md)
- [The shadow of finitely many atoms is built atom by atom](shadow-of-finitely-many-atoms.md)

## Proof route

By associativity, $\rho_x = S^\nu(\mu|_{]-\infty, x]})$ increases with $x$; since $\rho_{x'} - \rho_x \ge 0$ has mass $\mu(]x, x'])$, the family is also right-continuous in total variation. A proof must establish: that the prescribed values $\pi_{lc}(]-\infty, x] \times A) = \rho_x(A)$ determine a measure on $\mathbb R \times \mathbb R$, constructed from an increasing right-continuous family of finite measures (for instance as $\mu \otimes \kappa$ for a kernel $\kappa$ obtained from the densities of $x \mapsto \rho_x(A)$ with respect to $\mu$), with uniqueness by a π-λ argument; that its second marginal is at most $\nu$ with the same mass and hence equal to $\nu$; and the martingale identity (4), first for $\rho = 1_{]-\infty, x']}$, since $\int y\,d\rho_{x'} = \int x\,d\mu|_{]-\infty, x']}$, then for all bounded measurable $\rho$ by a monotone class argument.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Theorem 4.18 and its proof, Remark 4.19 and Example 4.20.
