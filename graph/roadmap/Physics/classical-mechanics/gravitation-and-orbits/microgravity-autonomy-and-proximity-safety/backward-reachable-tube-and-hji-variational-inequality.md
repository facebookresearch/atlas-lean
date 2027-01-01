# Backward reachable tube and Hamilton–Jacobi–Isaacs variational inequality

For the closed keep-out target $\mathcal{K} = \{\ell \le 0\}$, the backward reachable tube over horizon $T > 0$ is contained in the zero sublevel set $\{x : V(x, -T) \le 0\}$ of the avoid-game HJI value function $V$, and equals it when the outer infimum over disturbance strategies is attained wherever $V(x, -T) = 0$. The same sublevel set is that of the frozen-target Hamilton–Jacobi–Isaacs PDE.

Consider the two-player zero-sum proximity-safety differential game on $\mathbb{R}^n \times [-T, 0]$ ($T > 0$) with bounded uniformly Lipschitz dynamics $f(x, u, d)$, compact sets $\mathcal{U}, \mathcal{D}$, bounded Lipschitz target function $\ell : \mathbb{R}^n \to \mathbb{R}$, Isaacs Hamiltonian $H(x, p) = \max_{u \in \mathcal{U}} \min_{d \in \mathcal{D}} p^\top f(x, u, d)$, and avoid-game lower value function $V(x, t)$, the bounded continuous viscosity solution of

$$
-\min\Bigl\{\ell(x) - V(x, t),\; \frac{\partial V}{\partial t}(x, t) + H\bigl(x, \nabla_x V(x, t)\bigr)\Bigr\} = 0 \quad \text{on } \mathbb{R}^n \times (-T, 0), \qquad V(x, 0) = \ell(x).
$$

This is the variational inequality of [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/viability-kernel-of-the-minimum-payoff-game.md), with the minus sign that a terminal-value problem needs for the tests of the linked viscosity solutions.

Define the **backward reachable tube (BRT)** (capture basin) of the closed keep-out target $\mathcal{K} = \{x \in \mathbb{R}^n : \ell(x) \le 0\}$ over horizon $T > 0$ (Fisac et al. 2015, Section 2.3, Eq. (8b) and Proposition 2; Mitchell–Bayen–Tomlin 2005, Assumption 3 and Remark 1) as

$$
\operatorname{BRT}(T) = \Bigl\{x \in \mathbb{R}^n : \exists\,\beta \in \mathcal{B}(-T),\;\forall u \in \mathfrak{U}(-T),\;\exists s \in [-T, 0],\;\ell\bigl(\xi_{x,-T}^{u,\beta[u]}(s)\bigr) \le 0\Bigr\}.
$$

**Theorem (Backward reachable tube level-set characterization).**

1. **Backward reachable tube identity (Fisac et al. 2015, Proposition 2, with the attainment hypothesis made explicit here).** For every $T > 0$,

    $$
    \{x \in \mathbb{R}^n : V(x, -T) < 0\} \subseteq \operatorname{BRT}(T) \subseteq \{x \in \mathbb{R}^n : V(x, -T) \le 0\}.
    $$

    Suppose moreover that, at every $x$ with $V(x, -T) = 0$, the infimum over $\beta \in \mathcal{B}(-T)$ in the definition of $V(x, -T)$ is attained. Then

    $$
    \operatorname{BRT}(T) = \{x \in \mathbb{R}^n : V(x, -T) \le 0\}.
    $$

    Attainment cannot be dropped. On $\mathbb{R}^3$ let $\dot x_1 = d \in \{-1, 1\}$, $\dot x_2 = \min(1, x_1^2)$, $\dot x_3 = 1$, with a control that has no effect, and let $\ell$ be the distance to the point $(0, 0, T)$, capped at one. From the origin, rapid switching of $d$ makes the least distance arbitrarily small, so $V(0, -T) = 0$; but every trajectory has $x_2 > 0$ at the final time, the only time at which $x_3 = T$, so $0 \notin \operatorname{BRT}(T)$.

2. **Frozen-target PDE equivalence (Mitchell–Bayen–Tomlin 2005, Section III, Theorem 2).** The unique bounded uniformly continuous viscosity solution $\tilde V$ of the frozen-target Hamilton–Jacobi–Isaacs terminal-value PDE

    $$
    -\frac{\partial \tilde V}{\partial t}(x, t) - \min\bigl\{0,\; H\bigl(x, \nabla_x \tilde V(x, t)\bigr)\bigr\} = 0 \quad \text{on } \mathbb{R}^n \times (-T, 0), \qquad \tilde V(x, 0) = \ell(x),
    $$

    (with the same sign convention as above) has the same zero sublevel set, $\{\tilde V(\cdot, -T) \le 0\} = \{V(\cdot, -T) \le 0\}$. Under the attainment hypothesis of part 1 this set is $\operatorname{BRT}(T)$.

## Expansion

Breaking this result into modular ready pages (building on the existing HJI-VI value-function page) requires:

1. **Level-set capture-basin proof.** Prove directly from the Elliott–Kalton inf-sup definition of $V(x, -T)$ and closedness of $\mathcal{K} = \{\ell \le 0\}$ that $V(x, -T) < 0$ gives a strategy $\beta \in \mathcal{B}(-T)$ forcing $\min_{s \in [-T, 0]} \ell(\xi(s)) \le 0$ for all $u \in \mathfrak{U}(-T)$, that such a strategy gives $V(x, -T) \le 0$, and that at $V(x, -T) = 0$ a minimizing strategy is such a $\beta$ (Fisac et al. 2015, Section 2.3, Eq. (8b) and Proposition 2).
2. **Frozen-target PDE sublevel-set coincidence.** Prove by viscosity comparison that the zero sublevel set of $\tilde V$ solving $-\tilde V_t - \min\{0, H(x, \nabla \tilde V)\} = 0$ coincides with $\{V(\cdot, -T) \le 0\}$ (Mitchell–Bayen–Tomlin 2005, Section III, Theorem 2).

## Depends on

- [Viscosity solution of a first-order equation](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)
- [Comparison principle for first-order equations, continuous case](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/comparison-principle-continuous-case.md)
- [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/viability-kernel-of-the-minimum-payoff-game.md)
- [Two-player zero-sum differential game for spacecraft proximity safety](two-player-zero-sum-differential-game-for-proximity-safety.md)

## Proof depends on

- [Comparison principle for first-order equations, continuous case](../../../../Analysis/partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/comparison-principle-continuous-case.md)
- [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/viability-kernel-of-the-minimum-payoff-game.md)
- [Two-player zero-sum differential game for spacecraft proximity safety](two-player-zero-sum-differential-game-for-proximity-safety.md)

## Sources

- I. M. Mitchell, A. M. Bayen, and C. J. Tomlin, *A time-dependent Hamilton–Jacobi formulation of reachable sets for continuous dynamic games*, IEEE Transactions on Automatic Control 50(7) (2005), 947–957, [doi:10.1109/TAC.2005.851439](https://doi.org/10.1109/TAC.2005.851439), Section III, Assumption 3, Remark 1, and Theorem 2.
- J. F. Fisac, M. Chen, C. J. Tomlin, and S. S. Sastry, *Reach-avoid problems with time-varying dynamics, targets and constraints*, Proceedings of the 18th International Conference on Hybrid Systems: Computation and Control (HSCC), 2015, 11–20, [doi:10.1145/2728606.2728612](https://doi.org/10.1145/2728606.2728612), Proposition 2 (Closed-target backward reachable tube; the attainment hypothesis at level zero is added here).
- L. C. Evans and P. E. Souganidis, *Differential games and representation formulas for solutions of Hamilton–Jacobi–Isaacs equations*, Indiana University Mathematics Journal 33(5) (1984), 773–797, [doi:10.1512/iumj.1984.33.33040](https://doi.org/10.1512/iumj.1984.33.33040), Theorem 4.1.
