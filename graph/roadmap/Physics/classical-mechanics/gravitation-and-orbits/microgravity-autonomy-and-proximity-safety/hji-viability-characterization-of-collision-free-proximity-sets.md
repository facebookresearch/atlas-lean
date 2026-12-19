# Hamilton–Jacobi characterization of infinite-horizon viability kernels

For a controlled plant $\dot x = f(x, u)$ with compact $\mathcal{U}$ and convex velocity sets, the infinite-horizon Aubin viability kernel of a closed safe set $\mathcal{S} = \{g \ge 0\}$ equals the nested intersection $\bigcap_{T > 0} \{x : V(x, -T) \ge 0\}$ of the Hamilton–Jacobi value-function zero superlevel sets.

Let $\mathcal{S} = \{x \in \mathbb{R}^n : g(x) \ge 0\}$ be a closed proximity-operations safe set defined by a bounded Lipschitz function $g : \mathbb{R}^n \to \mathbb{R}$, and consider the single-player controlled plant $\dot x = f(x, u)$ with compact control set $\mathcal{U} \subset \mathbb{R}^m$, bounded uniformly Lipschitz dynamics $f$, and convex velocity sets $F(x) = \{f(x, u) : u \in \mathcal{U}\}$ for every $x \in \mathbb{R}^n$. For each horizon $T > 0$, let $V(x, t)$ ($t \in [-T, 0]$) be the zero-disturbance ($\mathcal{D} = \{0\}$) Hamilton–Jacobi safety value function of [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/hamilton-jacobi-reachability-safety-value-function.md) with terminal condition $V(x, 0) = g(x)$, and write $\mathcal{V}_T = \{x \in \mathbb{R}^n : V(x, -T) \ge 0\}$ for its closed $T$-horizon safe superlevel set.

**Theorem (Lygeros 2004, Theorem 5: infinite-horizon viability kernel from Hamilton–Jacobi reachability).** The family $\{\mathcal{V}_T\}_{T > 0}$ is nested and nonincreasing ($\mathcal{V}_{T_2} \subseteq \mathcal{V}_{T_1} \subseteq \mathcal{S}$ for $T_2 \ge T_1 > 0$), the pointwise limit $V_\infty(x) = \inf_{T > 0} V(x, -T) = \lim_{T \to \infty} V(x, -T)$ exists on $\mathbb{R}^n$, and the infinite-horizon Aubin viability kernel satisfies

$$
\operatorname{Viab}_F(\mathcal{S}) = \bigcap_{T > 0} \mathcal{V}_T = \{x \in \mathbb{R}^n : V_\infty(x) \ge 0\}.
$$

## Expansion

Decomposing this frontier theorem into ready concept pages requires:

1. **Horizon monotonicity of $V(x, -T)$.** Prove $V(x, -T_2) \le V(x, -T_1) \le g(x)$ for $T_2 \ge T_1 > 0$ from the minimum-over-time payoff definition, yielding nested closed sets $\mathcal{V}_{T_2} \subseteq \mathcal{V}_{T_1} \subseteq \mathcal{S}$ and existence of $V_\infty = \inf_{T > 0} V(\cdot, -T)$.
2. **Compactness of viable trajectories (Filippov selection).** Under bounded Lipschitz dynamics with compact convex velocity sets $F(x)$, extract an infinite-horizon viable trajectory $x : [0, \infty) \to \mathcal{S}$ from a sequence of $T_k$-horizon safe trajectories ($T_k \to \infty$) starting at any $x_0 \in \bigcap_{T > 0} \mathcal{V}_T$ (Lygeros 2004, Section 4, Theorem 5).

## Depends on

- [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/hamilton-jacobi-reachability-safety-value-function.md)
- [Viability kernel and robust discriminating kernel for continuous-time safety](viability-kernel-and-maximal-controlled-invariant-safe-set.md)

## Proof depends on

- [Hamilton–Jacobi–Isaacs reachability value function and least-restrictive safety filter](../../../../ComputerScience/machine-learning/neural-network-control-systems/safe-models-and-runtime-assurance/hamilton-jacobi-reachability-safety-value-function.md)
- [Viability kernel and robust discriminating kernel for continuous-time safety](viability-kernel-and-maximal-controlled-invariant-safe-set.md)

## Background

- [Backward reachable tube and Hamilton–Jacobi–Isaacs variational inequality](backward-reachable-tube-and-hji-variational-inequality.md): two-player finite-horizon backward reachable tube characterization
- [Passive safety and abort-invariant relative orbit sets for microgravity proximity operations](passive-safety-and-abort-invariant-relative-orbit-sets.md): zero-thrust invariant proximity sets

## Sources

- J. Lygeros, *On reachability and minimum cost optimal control*, Automatica 40(6) (2004), 917–927, [doi:10.1016/j.automatica.2004.01.012](https://doi.org/10.1016/j.automatica.2004.01.012), Section 4, Theorem 5 (Viability kernel from Hamilton–Jacobi reachability).
- J.-P. Aubin, A. M. Bayen, and P. Saint-Pierre, *Viability Theory: New Directions*, 2nd edition, Springer, 2011, [doi:10.1007/978-3-642-16684-6](https://doi.org/10.1007/978-3-642-16684-6), Chapter 11 (Hamilton–Jacobi characterization of viability kernels).
