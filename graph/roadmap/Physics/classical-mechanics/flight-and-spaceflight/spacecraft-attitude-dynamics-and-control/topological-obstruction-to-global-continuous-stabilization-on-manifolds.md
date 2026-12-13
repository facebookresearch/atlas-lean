# Topological obstruction to global continuous stabilization on non-contractible manifolds

No continuous vector field on a smooth connected non-contractible manifold $M$ (in particular, no compact boundaryless manifold of positive dimension) can admit a globally asymptotically stable equilibrium, because any basin of asymptotic attraction is contractible.

Let $M$ be a smooth connected finite-dimensional manifold without boundary of dimension $m \ge 1$, and let $X$ be a continuous vector field on $M$ generating a unique forward-complete continuous flow $\Phi : [0, \infty) \times M \to M$. An equilibrium $x^\star \in M$ ($X(x^\star) = 0$) is **globally asymptotically stable** if it is Lyapunov stable and $\lim_{t \to \infty} \Phi(t, x) = x^\star$ for every $x \in M$.

**Theorem (Bhat–Bernstein topological obstruction).**
1. **Contractibility of the domain of attraction.** If $x^\star \in M$ is an asymptotically stable equilibrium of a continuous flow $\Phi$ on $M$, then its domain of attraction $\mathcal{A}(x^\star) = \{x \in M : \lim_{t \to \infty} \Phi(t, x) = x^\star\}$ is an open, contractible subset of $M$ (and when $X$ is smooth and $m \notin \{4, 5\}$, $\mathcal{A}(x^\star)$ is diffeomorphic to $\mathbb{R}^m$ by Wilson's theorem).
2. **Global obstruction.** Consequently, if $M$ is not contractible, then no continuous vector field on $M$ has a globally asymptotically stable equilibrium. In particular, no compact connected manifold without boundary of dimension $m \ge 1$ admits a globally asymptotically stable continuous flow, and the same holds for any vector bundle $E \to M$ (such as the tangent bundle $TM$) over a non-contractible base $M$.

**Proof.** Let $U \subseteq \mathcal{A}(x^\star)$ be a coordinate neighborhood of $x^\star$ homeomorphic to an open ball in $\mathbb{R}^m$. By Bhat–Bernstein's continuous-flow retraction argument (using a continuous strict Lyapunov function $V : \mathcal{A}(x^\star) \to [0, \infty)$ vanishing solely at $x^\star$ with compact sublevel sets near $x^\star$ and strictly decreasing along non-equilibrium orbits; smooth by Wilson 1967 when $X$ is smooth), flowing along $\Phi$ constructs a strong deformation retraction of $\mathcal{A}(x^\star)$ onto a small sublevel set inside $U$ that contracts to $x^\star$, showing $\mathcal{A}(x^\star)$ is contractible. If $x^\star$ were globally asymptotically stable, then $M = \mathcal{A}(x^\star)$ would be contractible. Finally, a compact connected $m$-manifold without boundary ($m \ge 1$) has nonzero top $\mathbb{Z}/2\mathbb{Z}$-homology $H_m(M; \mathbb{Z}/2\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z} \neq 0$, hence cannot be contractible; and any vector bundle $E \to M$ deformation retracts onto its zero section $M$, so $E$ is homotopy equivalent to $M$ and likewise non-contractible.

## Depends on

- [Local asymptotic stability of the origin for a vector field](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Continuous motion planners and contractibility](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/topological-complexity-and-cspace-topology/continuous-motion-planners-and-contractibility.md)

## Proof depends on

- [Local asymptotic stability of the origin for a vector field](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/is-locally-asymptotically-stable.md)
- [Continuous motion planners and contractibility](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/topological-complexity-and-cspace-topology/continuous-motion-planners-and-contractibility.md)

## Background

- [Brockett's necessary condition for stabilisation](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/brockett-condition-of-is-locally-asympto.md): local topological obstruction to continuous stabilization of underactuated systems on Euclidean space
- [Topological complexity of spheres, tori, and SO(3)](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/topological-complexity-and-cspace-topology/topological-complexity-of-spheres-tori-and-so3.md): topological complexity quantifies the discontinuity needed for global motion planning on non-contractible configuration spaces

## Sources

- S. P. Bhat and D. S. Bernstein, *A topological obstruction to continuous global stabilization of rotational motion and the unwinding phenomenon*, Systems & Control Letters 39(1) (2000), 63–70, [doi:10.1016/S0167-6911(99)00090-0](https://doi.org/10.1016/S0167-6911(99)00090-0), Theorem 1 and Corollary 1.
- F. W. Wilson, *The structure of the level surfaces of a Lyapunov function*, Journal of Differential Equations 3(3) (1967), 323–329, [doi:10.1016/0022-0396(67)90035-6](https://doi.org/10.1016/0022-0396(67)90035-6), Theorem 2.2 (domain of attraction is diffeomorphic to Euclidean space).
