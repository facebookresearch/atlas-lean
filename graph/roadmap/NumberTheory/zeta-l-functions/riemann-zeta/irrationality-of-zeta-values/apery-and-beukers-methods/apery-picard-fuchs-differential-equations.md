# Picard–Fuchs differential equations for the Apéry generating functions

The generating function $y_2(t) = \sum_{n=0}^{\infty} b_n^{(2)} t^n$ (convergent for $|t| < \varphi^{-5}$) satisfies the second-order Fuchsian differential equation

$$
t(t^2 + 11t - 1)\, y_2''(t) + (3t^2 + 22t - 1)\, y_2'(t) + (t + 3)\, y_2(t) = 0,
$$

and the generating function $y_3(t) = \sum_{n=0}^{\infty} b_n t^n$ (convergent for $|t| < (\sqrt{2} - 1)^4$) satisfies the third-order Fuchsian Picard–Fuchs differential equation $L_3 y_3 = 0$, where

$$
L_3 = t^2(t^2 - 34t + 1)\frac{d^3}{dt^3} + 3t(2t^2 - 51t + 1)\frac{d^2}{dt^2} + (7t^2 - 112t + 1)\frac{d}{dt} + (t - 5).
$$

Moreover, the companion generating function $V(t) = \sum_{n=0}^{\infty} a_n t^n$ for $\zeta(3)$ satisfies the inhomogeneous equation $L_3 V(t) = 6$, and the companion generating function $V_2(t) = \sum_{n=0}^{\infty} a_n^{(2)} t^n$ for $\zeta(2)$ satisfies $t(t^2 + 11t - 1)V_2'' + (3t^2 + 22t - 1)V_2' + (t + 3)V_2 = -5$.

In terms of the Euler operator $\theta = t \frac{d}{dt}$, these operators read $t L_2 = -\theta^2 + t(11\theta^2 + 11\theta + 3) + t^2(\theta + 1)^2$ and $t L_3 = \theta^3 - t(34\theta^3 + 51\theta^2 + 27\theta + 5) + t^2(\theta + 1)^3$. Their regular singular points on $\mathbb{P}^1(\mathbb{C})$ are $\{0, \frac{-11 \pm 5\sqrt{5}}{2}, \infty\}$ and $\{0, (\sqrt{2} \pm 1)^4, \infty\}$ respectively, with maximal unipotent monodromy at $t = 0$.

## Depends on

- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)

## Proof depends on

- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)
- [Apéry's recurrence, Casoratian, and denominator bound for $\zeta(2)$](apery-zeta-two-recurrence-and-denominators.md)
- [A recurrence](../../../../diophantine-approximation/transcendence-irrationality/recurrence/a-recurrence.md)
- [B recurrence](../../../../diophantine-approximation/transcendence-irrationality/recurrence/b-recurrence.md)

## Proof route

Applying $\theta = t \frac{d}{dt}$ termwise to a power series $\sum_{n=0}^{\infty} u_n t^n$ multiplies the $n$-th coefficient by $n$, so for $m \ge 2$ the coefficient of $t^m$ in $\bigl(\theta^3 - t(34\theta^3 + 51\theta^2 + 27\theta + 5) + t^2(\theta + 1)^3\bigr) \sum u_n t^n$ equals $m^3 u_m - (34(m-1)^3 + 51(m-1)^2 + 27(m-1) + 5)u_{m-1} + (m-1)^3 u_{m-2} = 0$. The $t^0$ coefficient vanishes and the $t^1$ coefficient equals $u_1 - 5 u_0$, which is $0$ for $u_n = b_n$ (since $b_0 = 1, b_1 = 5$) and $6$ for $u_n = a_n$ (since $a_0 = 0, a_1 = 6$). Dividing by $t$ and expanding $\theta^k$ in ordinary derivatives gives $L_3 y_3 = 0$ and $L_3 V = 6$. The identical calculation for $t L_2$ uses $b_1^{(2)} - 3 b_0^{(2)} = 0$ and $a_1^{(2)} - 3 a_0^{(2)} = 5$, yielding $L_2 y_2 = 0$ and $L_2 V_2 = -5$.

## Sources

- F. Beukers and C. A. M. Peters, [*A family of K3 surfaces and $\zeta(3)$*](https://doi.org/10.1515/crll.1984.351.42), *Journal für die reine und angewandte Mathematik* 351 (1984), pp. 42–54, §1–§2.
- F. Beukers, *Irrationality of $\pi^2$, periods of an elliptic curve and $\Gamma_1(5)$*, in *Diophantine Approximations and Transcendental Numbers* (Luminy, 1982), Progress in Mathematics 31, Birkhäuser, 1983, pp. 47–66.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), §1.11.
