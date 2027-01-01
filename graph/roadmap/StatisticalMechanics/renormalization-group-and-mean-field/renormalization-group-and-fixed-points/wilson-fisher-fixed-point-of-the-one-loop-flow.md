# Wilson–Fisher fixed point of the one-loop flow

For small $\epsilon = 4 - d > 0$, the one-loop flow of the $O(N)$ $\phi^4$ couplings has, besides the Gaussian fixed point, a fixed point at $u^* = \frac{48\pi^2}{N+8}\epsilon + O(\epsilon^2)$ and $r^* = -\frac{N+2}{2(N+8)}\epsilon + O(\epsilon^2)$.

Let $N \ge 1$ and $\epsilon = 4 - d$, with $K_d = S_{d-1}/(2\pi)^d$, so that $K_4 = 1/(8\pi^2)$. Consider the [one-loop momentum-shell flow](one-loop-momentum-shell-flow-of-o-n-phi4.md) on $r > -1$:

$$
\frac{dr}{d\ell} = 2r + \frac{N+2}{6}\, K_d\, \frac{u}{1 + r},
\qquad
\frac{du}{d\ell} = \epsilon\, u - \frac{N+8}{6}\, K_d\, \frac{u^2}{(1 + r)^2}.
$$

1. (Gaussian fixed point.) The point $(r, u) = (0, 0)$ is a fixed point. The linearization of the flow there is triangular with diagonal entries $2$ and $\epsilon$; for $\epsilon > 0$ both are positive, so both directions are relevant.

2. (Wilson–Fisher fixed point.) For small $\epsilon > 0$, the flow has a second fixed point $(r^*, u^*)$, with $u^* > 0$,

    $$
    u^* = \frac{6\, (1 + r^*)^2}{(N + 8)\, K_d}\, \epsilon = \frac{48\pi^2}{N + 8}\, \epsilon + O(\epsilon^2),
    \qquad
    r^* = -\frac{N + 2}{2(N + 8)}\, \epsilon + O(\epsilon^2).
    $$

As in the [one-loop flow](one-loop-momentum-shell-flow-of-o-n-phi4.md), the sources' couplings are $u/4!$ here, and their $K$ and $\Lambda$ are $1$.

## Depends on

- [One-loop momentum-shell flow of the $O(N)$ $\phi^4$ couplings](one-loop-momentum-shell-flow-of-o-n-phi4.md): the flow equations.

## Proof depends on

Setting both right-hand sides to zero: $du/d\ell = 0$ with $u \ne 0$ gives the first expression for $u^*$, and $dr/d\ell = 0$ then gives $r^*$ to first order in $\epsilon$; at $(0, 0)$ the partial derivatives give the linearization.

## Sources

- M. Kardar, *Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare 8.334, Spring 2014, lecture notes: [Lecture 10](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec10/), §IV.E, eq. (IV.45) (linearization at the Gaussian fixed point); [Lecture 11](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec11/), §IV.G, eq. (IV.55) (the nontrivial fixed point).
- D. Tong, [*Statistical Field Theory*](https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf), University of Cambridge lecture notes, Michaelmas Term 2017, §3.5, p. 90 (the Wilson–Fisher fixed point for $N = 1$), and §4.2.2, p. 110 (the $O(N)$ model).
