# Local energy space of a conductivity

For a measurable symmetric matrix field $A$ on $\mathbb R^d$ with positive lower and upper bounds $\lambda,\Lambda$, assume $\lambda^{-1}$ and $\Lambda$ are locally integrable. Put

$$
\mathcal E_A(u,v)=\int_{\mathbb R^d}(\nabla u)^\top A\nabla v\,dx.
$$

The form domain $\mathcal F_A$ is the closure of $C_c^\infty(\mathbb R^d)$ for the norm $(\|u\|_{L^2(dx)}^2+\mathcal E_A(u,u))^{1/2}$. Membership in $\mathcal F_{A,\mathrm{loc}}$ means agreeing almost everywhere on each bounded ball with some member of $\mathcal F_A$, possibly different for each ball. A member $u$ of this local space is weakly $A$-harmonic if $\mathcal E_A(u,\varphi)=0$ for every smooth compactly supported test function $\varphi$, using weak gradients.

## Depends on

- [Dirichlet form](../../../../Probability/markov-chains/dirichlet-forms/is-dirichlet-form.md)
- [Weak derivative](../../../../Analysis/function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §2.1, (2.2), p. 1541; §2.2, p. 1543; §4.2, p. 1556.
