# Critical depinning force and unique steady-state velocity

For a finite elastic system in a periodic pinning force field, Middleton's no-passing rule yields a unique initial-condition-independent asymptotic velocity $v(f)$ and a sharp critical depinning threshold $f_c = \sup\{f : v(f) \le 0\}$.

Let $\Lambda$ be a finite nonempty connected graph with symmetric couplings $J_{xy} \ge 0$, $\eta > 0$, and suppose the pinning force $F(x, u)$ is $C^1$, globally Lipschitz, and $a$-periodic in $u$ with period $a > 0$ ($F(x, u + a) = F(x, u)$ for all $x \in \Lambda$ and $u \in \mathbb{R}$, hence uniformly bounded with $M := \sup_{x, u} |F(x, u)| < \infty$).

**Theorem (Middleton, 1992; Narayan–Fisher, 1993).** For every constant driving force $f \in \mathbb{R}$:

1. (Initial-condition-independent asymptotic velocity.) There exists a unique real number $v(f) \in \mathbb{R}$ such that for every initial configuration $u^{(0)} \in \mathbb{R}^\Lambda$ and every site $x \in \Lambda$,

$$
\lim_{t \to \infty} \frac{u_x(t)}{t} = v(f).
$$

2. (Monotonicity, continuity, and linear asymptotes.) The velocity function $f \mapsto v(f)$ is nondecreasing and continuous on $\mathbb{R}$ (though typically non-Lipschitz at the threshold, where e.g. $v(f) = \sqrt{f^2 - 1}$ for $\dot{u} = f - \sin u$ has diverging derivative as $f \downarrow 1$). Moreover, summing the equation over $x \in \Lambda$ cancels the elastic forces and gives $v(f) \ge (f - M) / \eta > 0$ for $f > M$ and $v(f) \le (f + M) / \eta < 0$ for $f < -M$.

3. (Critical depinning thresholds and pinned-to-sliding dichotomy.) Define the upper and lower *critical depinning forces*

$$
f_c := \sup\{f \in \mathbb{R} : v(f) \le 0\} \in [-M, M],
\qquad
f_c^- := \inf\{f \in \mathbb{R} : v(f) \ge 0\} \in [-M, f_c].
$$

Then:
   - for $f \in [f_c^-, f_c]$, $v(f) = 0$, there exists at least one pinned equilibrium $u^*$ at force $f$, and every trajectory remains bounded for all $t \ge 0$;
   - for $f > f_c$, $v(f) > 0$, no pinned equilibrium exists, and all trajectories synchronize asymptotically up to time translation onto a unique periodic forward sliding state with period $T = a / v(f)$ (and symmetrically $v(f) < 0$ with backward sliding for $f < f_c^-$).

## Depends on

- [Overdamped elastic interface depinning dynamics](overdamped-elastic-depinning-dynamics.md): overdamped elastic depinning dynamics and pinned equilibria
- [Middleton's no-passing theorem](middleton-no-passing-theorem.md): Middleton's no-passing order preservation

## Proof depends on

- [Middleton's no-passing theorem](middleton-no-passing-theorem.md): sandwiching any initial state between integer-period shifts $u(0) - k a \mathbf{1} \le v(0) \le u(0) + k a \mathbf{1}$

## Sources

- A. A. Middleton, "Asymptotic uniqueness of the sliding state for charge-density waves", *Physical Review Letters* 68 (1992), 670–673, [doi:10.1103/PhysRevLett.68.670](https://doi.org/10.1103/PhysRevLett.68.670).
- O. Narayan and D. S. Fisher, "Threshold critical dynamics of driven interfaces in random media", *Physical Review B* 48 (1993), 7030–7042, §II, [doi:10.1103/PhysRevB.48.7030](https://doi.org/10.1103/PhysRevB.48.7030).
