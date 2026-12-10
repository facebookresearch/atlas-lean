# Middleton's no-passing theorem

Under overdamped cooperative elastic depinning dynamics, the coordinatewise partial order between two interface trajectories is preserved for all forward times: interfaces never overtake one another, and forward motion remains forward forever.

Let $\Lambda$ be a finite nonempty site set, let $\eta > 0$, let $J_{xy} \ge 0$ for all $x \neq y \in \Lambda$, and let $F : \Lambda \times \mathbb{R} \to \mathbb{R}$ be $C^1$ and globally Lipschitz in its second argument at every site $x \in \Lambda$. Write $u \le v$ for the coordinatewise order $u_x \le v_x$ for all $x \in \Lambda$.

**Theorem (Middleton's No-Passing Theorem, 1992).**

1. (Order preservation.) Suppose $u(t)$ and $v(t)$ solve the overdamped elastic depinning equation on $[0, \infty)$ with continuous driving forces $f_u(t)$ and $f_v(t)$ satisfying $f_u(t) \le f_v(t)$ for all $t \ge 0$ and ordered initial states $u(0) \le v(0)$. Then

$$
u_x(t) \le v_x(t) \qquad \text{for all } x \in \Lambda \text{ and all } t \ge 0.
$$

2. (Preservation of forward motion.) Suppose $f(t)$ is nondecreasing on $[0, \infty)$ and the initial state satisfies nonnegative initial velocity $\dot{u}_x(0) \ge 0$ for every $x \in \Lambda$. Then $\dot{u}_x(t) \ge 0$ for every $x \in \Lambda$ and every $t \ge 0$.

3. (Stability of the parabolic-well variant.) Both conclusions continue to hold verbatim when the drive is replaced by $m^2(w(t) - u_x(t))$ with $m^2 > 0$ and ordered (respectively nondecreasing) driving positions $w_u(t) \le w_v(t)$.

*Proof idea.* For part 1, given any $\varepsilon > 0$, let $v^\varepsilon(t)$ solve the ODE with $f_v(t) + \varepsilon$ and $v^\varepsilon(0) = v(0) + \varepsilon \mathbf{1}$. At any putative first time $t_* > 0$ where $\min_x (v_x^\varepsilon(t_*) - u_x(t_*)) = 0$, attained at site $x_*$, one has $v_{x_*}^\varepsilon(t_*) = u_{x_*}(t_*)$ and $v_y^\varepsilon(t_*) \ge u_y(t_*)$ for all $y \in \Lambda$, hence $\eta \frac{d}{dt}(v_{x_*}^\varepsilon - u_{x_*})(t_*) = \sum_y J_{x_* y}(v_y^\varepsilon - u_y) + (f_v - f_u + \varepsilon) \ge \varepsilon > 0$, contradicting minimality at $t_*$. Letting $\varepsilon \downarrow 0$ yields $u(t) \le v(t)$ for all $t \ge 0$. For part 2, since $F(x, \cdot)$ is $C^1$, the velocity vector $v_x(t) := \dot{u}_x(t)$ satisfies the linear cooperative ODE $\eta \dot{v}_x = \sum_y J_{xy}(v_y - v_x) + \partial_u F(x, u_x(t)) v_x + \dot{f}(t)$ (equivalently, applying the $\varepsilon$-perturbation $u^\varepsilon(t)$ with drive $f(t) + \varepsilon$ ensures $\dot{u}_x^\varepsilon(0) \ge \varepsilon/\eta > 0$, hence $u^\varepsilon(h) \ge u^\varepsilon(0)$ for small $h > 0$, and part 1 propagates $u^\varepsilon(t + h) \ge u^\varepsilon(t)$ to all $t \ge 0$).

## Depends on

- [Overdamped elastic interface depinning dynamics](overdamped-elastic-depinning-dynamics.md): overdamped cooperative elastic depinning ODE with $J_{xy} \ge 0$

## Proof depends on

- [Overdamped elastic interface depinning dynamics](overdamped-elastic-depinning-dynamics.md): Lipschitz well-posedness and quasimonotonicity of the right-hand side

## Sources

- A. A. Middleton, "Asymptotic uniqueness of the sliding state for charge-density waves", *Physical Review Letters* 68 (1992), 670–673, Theorem (No-Passing Rule), [doi:10.1103/PhysRevLett.68.670](https://doi.org/10.1103/PhysRevLett.68.670).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §3.1, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
