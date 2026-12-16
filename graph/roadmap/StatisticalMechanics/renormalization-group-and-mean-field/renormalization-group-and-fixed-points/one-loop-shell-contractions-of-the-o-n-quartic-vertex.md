# One-loop shell contractions of the $O(N)$ quartic vertex

Averaging the quartic interaction of the $O(N)$ $\phi^4$ model over one momentum shell shifts the quadratic coupling by $\frac{N+2}{6}u\int G$ at first order and the quartic coupling by $-\frac{N+8}{6}u^2\int G^2$ at second order.

Let $d \ge 1$, $N \ge 1$, $\Lambda > 0$ and $b > 1$. Take the $N$-component action $S[\phi; r, u]$ of the [momentum-shell renormalization group](first-order-momentum-shell-recursion-relations.md), with quadratic part $\int_{|k| \le \Lambda} \frac{d^d k}{(2\pi)^d}\, \frac{1}{2}(|k|^2 + r)|\hat\phi(k)|^2$ and quartic part

$$
U[\phi] = \frac{u}{4!} \int_{\mathbb{R}^d} d^d x\, \big(\|\phi(x)\|_2^2\big)^2 .
$$

Fourier modes are $\hat\phi(k) = \int_{\mathbb{R}^d} d^d x\, e^{i k \cdot x} \phi(x)$, so that $\phi(x) = \int \frac{d^d k}{(2\pi)^d}\, e^{-i k \cdot x} \hat\phi(k)$, as in Kardar. Split $\phi = \phi_< + \phi_>$ into slow modes ($|k| \le \Lambda/b$) and shell modes ($\Lambda/b < |k| \le \Lambda$), and let $r > -(\Lambda/b)^2$. Average over the shell modes with the Gaussian weight of the quadratic part: $\langle \cdot \rangle_>$ is the Gaussian average with $\langle \hat\phi_{>,\alpha}(k)\, \hat\phi_{>,\beta}(k') \rangle_> = \delta_{\alpha\beta}\, (2\pi)^d \delta^d(k + k')\, G(k)$ for shell momenta, where $G(k) = 1/(|k|^2 + r) > 0$ and $\alpha, \beta \in \{1, \dots, N\}$ index the components. Write $\int_> f = \int_{\Lambda/b < |k| \le \Lambda} \frac{d^d k}{(2\pi)^d} f(k)$. The coarse-grained action is $S_<[\phi_<] + \langle U \rangle_> - \frac{1}{2}\big(\langle U^2 \rangle_> - \langle U \rangle_>^2\big) + \cdots$, up to a constant, where $S_<$ is the quadratic part restricted to slow modes.

1. (First order.) The part of $\langle U[\phi_< + \phi_>] \rangle_>$ that is quadratic in $\phi_<$ is

    $$
    \frac{1}{2} \cdot \frac{N+2}{6}\, u \Big( \int_> G \Big) \int_{\mathbb{R}^d} d^d x\, \|\phi_<(x)\|_2^2 .
    $$

    To first order in $u$, the coefficient $r$ becomes $\tilde r = r + \frac{N+2}{6}\, u \int_> G$, while the coefficient of $\frac{1}{2}|k|^2$ and the quartic coupling are unchanged.

2. (Second order.) The terms of $-\frac{1}{2}\big(\langle U^2 \rangle_> - \langle U \rangle_>^2\big)$ with four slow fields and two contracted pairs of shell fields form, at zero external momenta, the quartic term

    $$
    -\frac{1}{4!} \cdot \frac{N+8}{6}\, u^2 \Big( \int_> G^2 \Big) \int_{\mathbb{R}^d} d^d x\, \big(\|\phi_<(x)\|_2^2\big)^2 .
    $$

    To second order in $u$ and at zero external momenta, the quartic coupling becomes $\tilde u = u - \frac{N+8}{6}\, u^2 \int_> G^2$.

The sources write the quartic term without the factor $\frac{1}{4!}$: Kardar's coupling $u$ and Tong's $g$ are $u/4!$ here, and Kardar's coefficient $K$ of $|q|^2$ is $1$ here, so their factors $4(n+2)$ and $4(n+8)$, with $n = N$, are $\frac{N+2}{6}$ and $\frac{N+8}{6}$ in this normalization.

Averages of an odd number of shell fields vanish. The statement does not cover the momentum dependence of the second-order quartic term, the terms of order six in $\phi_<$ that the second order generates, the second-order correction to $\tilde r$, or field-independent constants.

## Depends on

- [First-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian](first-order-momentum-shell-recursion-relations.md): the action, the cutoff and the split into slow and shell modes; its $t$, $K$ and $u$ are $r$, $1$ and $u/4!$ here.

## Proof depends on

Wick's theorem for Gaussian averages (Kardar, Lecture 9, eq. (IV.9)), which has no page here, and a count of the contractions of the vertex: Kardar's table (IV.35) for the first order and his eqs. (IV.48)–(IV.50) for the second.

## Sources

- M. Kardar, *Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare 8.334, Spring 2014, lecture notes: [Lecture 9](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec9/), §IV.A, eq. (IV.9) (Wick's theorem); [Lecture 10](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec10/), §IV.E, eqs. (IV.33)–(IV.39) (first order); [Lecture 11](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec11/), §IV.F, eqs. (IV.47)–(IV.50), and §IV.G, eq. (IV.51) (second order).
- D. Tong, [*Statistical Field Theory*](https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf), University of Cambridge lecture notes, Michaelmas Term 2017, §4.2.2, pp. 109–110 (the first- and second-order corrections for the $O(N)$ model, with coupling $g$).
