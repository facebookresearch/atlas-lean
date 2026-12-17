# Mertikopoulos–Papadimitriou–Piliouras: follow-the-regularized-leader is Poincaré recurrent in zero-sum games

In a two-player zero-sum game with an interior Nash equilibrium, almost every trajectory of continuous-time follow-the-regularized-leader dynamics, including the replicator dynamics, returns arbitrarily close to its starting point infinitely often, so almost every trajectory is either stationary or non-convergent.

**Theorem (Mertikopoulos, Papadimitriou and Piliouras, 2018).** Let $\Gamma$ be a finite two-player zero-sum game with mixed strategy spaces $X_i = \Delta(A_i)$, $i \in \{1, 2\}$, and payoff vectors $v_i(x) = (u_i(\alpha_i; x_{-i}))_{\alpha_i \in A_i}$, and suppose $\Gamma$ has a Nash equilibrium $x^*$ in the relative interior of $X_1 \times X_2$ (an interior equilibrium). For each player let $h_i : X_i \to \mathbb R$ be a regularizer that is continuous and strictly convex on $X_i$ and smooth on the relative interior of every face of $X_i$, with choice map $Q_i(y_i) = \arg\max_{x_i \in X_i} \{\langle y_i, x_i \rangle - h_i(x_i)\}$ (the entropy $h_i(x) = \sum_\alpha x_\alpha \log x_\alpha$ gives the replicator dynamics, the Euclidean $h_i = \frac12 \|x_i\|^2$ the projection dynamics). Follow-the-regularized-leader (FoReL) is the system

$$
y_i(t) = y_i(0) + \int_0^t v_i(x(s))\, ds, \qquad x_i(t) = Q_i(y_i(t)).
$$

Then, for Lebesgue-almost every initial condition $x(0) = Q(y(0))$, there is an increasing sequence of times $t_n \to \infty$ with $x(t_n) \to x(0)$; that is, almost every trajectory of play is recurrent. More precisely, fixing a reference action $\hat\alpha_i$ for each player, the score differences $z_{i\alpha} = y_{i\alpha} - y_{i\hat\alpha_i}$ form an autonomous system $\dot z = V(z)$ that is divergence free, the coupling $G(y) = \sum_i [h_i^*(y_i) - \langle y_i, x_i^* \rangle]$, with $h_i^*$ the convex conjugate, is constant along every solution, and every solution $z(t)$ stays bounded; Poincaré's recurrence theorem then gives recurrence of almost every $z$, which transfers to $x = Q(y)$.

## Expansion

The proof has three steps. First, $Q_i(y_i)$ is unchanged when a constant is added to every coordinate of $y_i$, so $x$ is a function of the score differences $z$, and $\dot z_{i\alpha} = v_{i\alpha}(x) - v_{i\hat\alpha_i}(x)$ is an autonomous system. Its divergence vanishes because $v_i$ does not depend on player $i$'s own strategy, so by Liouville's formula the flow preserves volume. Second, $\frac{d}{dt} G = \sum_i \langle v_i(x), x_i - x_i^* \rangle = u_1(x_1, x_2) - u_1(x_1^*, x_2) + u_2(x_1, x_2) - u_2(x_1, x_2^*)$, which is $0$ in a zero-sum game with interior equilibrium $x^*$, because each player's payoff against an interior equilibrium strategy of the opponent does not depend on its own strategy. Third, invariance of $G$ bounds the score differences along every solution, so Poincaré's recurrence theorem for volume-preserving flows with bounded orbits applies.

A recurrent trajectory that converges must converge to its own starting point, which is then a rest point of the dynamics; hence almost every trajectory is either stationary or non-convergent. Separately, the invariant excludes convergence to the interior equilibrium itself from any other initial point: $G(y) + \sum_i h_i(x_i^*)$ is the Fenchel coupling of $x^*$ and $y$, which is nonnegative and vanishes exactly when $Q(y) = x^*$, and along a trajectory with $x(t) \to x^*$ and bounded score differences it tends to $0$; being constant, it is then $0$ throughout, so $x(t) = x^*$ for all $t$.

Key unstated prerequisites needed before this node is ready for formalization:

- Continuous-time FoReL with a regularizer as above, its choice map $Q_i = \nabla h_i^*$, and invariance of $Q_i$ under constant shifts of the scores.
- Liouville's formula for divergence-free vector fields and Poincaré's recurrence theorem for volume-preserving flows whose orbits stay in a bounded set.
- The bound on score differences implied by a fixed value of the coupling $G$, and the properties of the Fenchel coupling used for the final remark.
- Interior Nash equilibria of two-player zero-sum games and the indifference property of interior equilibrium strategies.

## Depends on

- [Von Neumann's minimax theorem](../von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Proof depends on

- [Von Neumann's minimax theorem](../von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Multiplicative weights diverge from interior equilibria in zero-sum games](../adaptive-heuristics/last-iterate-convergence-in-monotone-games/mwu-last-iterate-divergence-zero-sum.md)

## Sources

- Panayotis Mertikopoulos, Christos Papadimitriou and Georgios Piliouras, "Cycles in adversarial regularized learning", *Proceedings of the Twenty-Ninth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2018)*, 2018, 2703–2717, [https://doi.org/10.1137/1.9781611975031.172](https://doi.org/10.1137/1.9781611975031.172) (main theorem on recurrence, stated in the abstract).
- Panayotis Mertikopoulos, Christos Papadimitriou and Georgios Piliouras, "Cycles in adversarial regularized learning", arXiv version, [https://arxiv.org/abs/1709.02738v1](https://arxiv.org/abs/1709.02738v1) (Section 3 for FoReL and the regularizer assumptions; Definition 4.1; Theorem 4.2 and its proof, including equations (4.1)–(4.9)).
