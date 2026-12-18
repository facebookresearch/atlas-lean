# Sontag's universal stabilizing feedback formula

Given a smooth Control Lyapunov Function $V$ for $\dot x = f(x) + g(x) u$ with $a = L_f V$ and $b = L_g V^\top$, Sontag's explicit universal feedback law is smooth on $\mathbb{R}^n \setminus \{0\}$, continuous at $0$ under the small control property, and enforces strict Lyapunov decrease $\dot V = -\sqrt{a^2 + \|b\|_2^4} < 0$ everywhere away from the origin.

Let $V : \mathbb{R}^n \to [0, \infty)$ be a smooth proper CLF for the smooth control-affine system $\dot x = f(x) + g(x) u$ ($f(0) = 0$), and write $a(x) = L_f V(x) \in \mathbb{R}$ and $b(x) = L_g V(x)^\top \in \mathbb{R}^m$. Define **Sontag's universal feedback** $k : \mathbb{R}^n \to \mathbb{R}^m$ by

$$
k(x) = \begin{cases} -\dfrac{a(x) + \sqrt{a(x)^2 + \|b(x)\|_2^4}}{\|b(x)\|_2^2} \, b(x) & \text{if } b(x) \ne 0, \\[8pt] 0 & \text{if } b(x) = 0. \end{cases}
$$

**Theorem (Sontag, 1989).**

1. **Strict Lyapunov decrease.** For every $x \in \mathbb{R}^n \setminus \{0\}$, the closed-loop time derivative of $V$ equals

    $$
    L_f V(x) + L_g V(x) k(x) = -\sqrt{a(x)^2 + \|b(x)\|_2^4} < 0.
    $$

2. **Smoothness away from the origin.** The function $k$ is $C^\infty$ on $\mathbb{R}^n \setminus \{0\}$ (including across points $x \ne 0$ where $b(x) = 0$, because $a(x) < 0$ there).

3. **Continuity at the origin under SCP.** If $V$ satisfies the small control property, then $k$ is continuous at $x = 0$ with $k(0) = 0$, and the origin is globally asymptotically stable for $\dot x = f(x) + g(x) k(x)$.

**Proof.** When $b(x) \ne 0$, substituting $k(x)$ into $a(x) + b(x)^\top k(x)$ cancels $\|b(x)\|_2^2$ and yields $a + b^\top k(x) = -\sqrt{a^2 + \|b\|_2^4} < 0$. When $b(x) = 0$ and $x \ne 0$, the CLF condition forces $a(x) < 0$, so $a(x) + b(x)^\top 0 = a(x) = -\sqrt{a(x)^2 + 0} < 0$, proving part 1. For part 2, on the open set $\Omega = \{(a, \beta) : \beta > 0 \text{ or } a < 0\}$ (which contains $(a(x), \|b(x)\|_2^2)$ for all $x \ne 0$), the scalar function $\phi(a, \beta) = \frac{a + \sqrt{a^2 + \beta^2}}{\beta}$ (with $\phi(a, 0) = 0$ for $a < 0$) is real-analytic: rationalizing the numerator gives $\phi(a, \beta) = \frac{\beta}{\sqrt{a^2 + \beta^2} - a}$, whose denominator $\sqrt{a^2 + \beta^2} - a$ is strictly positive everywhere on $\Omega$. Hence $k(x) = -\phi(a(x), \|b(x)\|_2^2) b(x)$ is smooth on $\mathbb{R}^n \setminus \{0\}$. Under SCP, for any $\varepsilon > 0$ and small $x \ne 0$ there exists $u$ with $\|u\|_2 < \varepsilon$ and $a(x) + b(x)^\top u < 0$, giving $a(x) < \varepsilon \|b(x)\|_2$ and hence

$$
\|k(x)\|_2 \le \varepsilon + \sqrt{\varepsilon^2 + \|b(x)\|_2^2} \longrightarrow 2\varepsilon
$$

as $x \to 0$ (since $b(0) = 0$); thus $k(x) \to 0$, yielding continuity at $0$ and global asymptotic stability.

## Depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)

## Proof depends on

- [Control Lyapunov function for control-affine systems](control-lyapunov-function-for-control-affine-systems.md)

## Background

- [Artstein's theorem on control-Lyapunov stabilizability](artstein-theorem-on-control-lyapunov-stabilizability.md): existential equivalence proved constructively by Sontag's formula.

## Sources

- E. D. Sontag, *A 'Universal' Construction of Artstein's Theorem on Nonlinear Stabilization*, Systems & Control Letters 13(2) (1989), 117–123, [doi:10.1016/0167-6911(89)90028-5](https://doi.org/10.1016/0167-6911(89)90028-5), universal stabilizing feedback formula.
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998, [doi:10.1007/978-1-4612-0577-7](https://doi.org/10.1007/978-1-4612-0577-7), Chapter 5, Sontag's universal formula.
