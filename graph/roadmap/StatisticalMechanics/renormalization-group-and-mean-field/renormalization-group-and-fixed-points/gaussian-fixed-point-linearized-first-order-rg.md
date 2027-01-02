# Linearized first-order RG and the stability of the Gaussian fixed point

At the Gaussian fixed point $t^* = u^* = 0$, the first-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian linearize to an upper-triangular matrix with eigenvalues $y_t = 2$ and $y_u = 4 - d$: exactly one eigenvalue is positive for $d > 4$, and both are for $d < 4$.

Let $d \ge 1$ and $n \ge 1$ be integers, let $\Lambda > 0$, $K > 0$, and $K_d = S_d / (2\pi)^d$, with $S_d = 2\pi^{d/2} / \Gamma(d/2)$. The [first-order momentum-shell recursion relations](first-order-momentum-shell-recursion-relations.md) of the $n$-component Landau–Ginzburg Hamiltonian, in differential form with $b = e^{\ell}$, are

$$
\frac{dt}{d\ell} = 2 t + \frac{4 u (n + 2) K_d \Lambda^d}{t + K \Lambda^2}, \qquad \frac{du}{d\ell} = (4 - d)\, u.
$$

**Theorem.**

1. Writing $t = t^* + \delta t$ and $u = u^* + \delta u$ near the fixed point $t^* = u^* = 0$, the linearized recursion relations are

    $$
    \frac{d}{d\ell} \begin{pmatrix} \delta t \\ \delta u \end{pmatrix} = \begin{pmatrix} 2 & \dfrac{4 (n + 2) K_d \Lambda^{d - 2}}{K} \\ 0 & 4 - d \end{pmatrix} \begin{pmatrix} \delta t \\ \delta u \end{pmatrix}.
    $$

2. The matrix is upper triangular, so its eigenvalues are its diagonal entries, $y_t = 2$ and $y_u = 4 - d$: the same values as [power counting at the Gaussian fixed point](gaussian-fixed-point-power-counting.md) gives. The eigenvalue $y_t = 2$ belongs to the direction $\delta u = 0$.
3. For $d > 4$ only $y_t$ is positive, so the Gaussian fixed point has exactly one expanding eigendirection, $\delta u = 0$; it is stable on the critical surface, which is tangent to the other eigendirection. A perturbation with $\delta t = 0$ and $\delta u \ne 0$ is not an eigenvector: the positive off-diagonal entry makes $\delta t$ nonzero, so in general it also excites the expanding direction. For $d < 4$ both eigenvalues are positive, and the fixed point is unstable in both directions. For $d = 4$, $y_u = 0$.

## Depends on

- [First-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian](first-order-momentum-shell-recursion-relations.md): the recursion relations in differential form
- [Power counting at the Gaussian fixed point](gaussian-fixed-point-power-counting.md): the exponents $y_2 = 2$ and $y_4 = 4 - d$ of dimensional analysis, which the eigenvalues match
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): eigenvalues of the linearized RG and relevant directions

## Proof depends on

None.

## Sources

- M. Kardar, *8.334 Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare, Spring 2014, Lecture Note 10, §IV.E "Perturbative RG (First Order)", p. 62, eqs. (IV.44)–(IV.45) and the text after them. <https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec10/>
- D. Tong, *Statistical Field Theory*, University of Cambridge Part III Mathematical Tripos lecture notes, Michaelmas Term 2017, §3.3.1 "In the Vicinity of the Fixed Point", pp. 70–71 (the quartic coupling scales as $\zeta^{4 - d}$: irrelevant for $d > 4$, relevant for $d < 4$, marginal for $d = 4$, where corrections decide); §3.5 "The Epsilon Expansion", p. 90 (the formula $\Omega_{d-1} = 2\pi^{d/2} / \Gamma(d/2)$ for the total surface measure of $\{x \in \mathbb R^d : |x| = 1\}$, which is $S_d$ here). <https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf>
