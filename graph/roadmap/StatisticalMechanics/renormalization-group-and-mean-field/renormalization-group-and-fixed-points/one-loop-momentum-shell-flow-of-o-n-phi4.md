# One-loop momentum-shell flow of the $O(N)$ $\phi^4$ couplings

Combining one shell integration at one loop with the rescaling of the momentum-shell renormalization group gives differential recursion relations for the couplings $(r, u)$ of the $O(N)$ $\phi^4$ model in $d = 4 - \epsilon$.

Let $d \ge 1$, $N \ge 1$, $\epsilon = 4 - d$, and take the action $S[\phi; r, u]$ of the [one-loop shell contractions](one-loop-shell-contractions-of-the-o-n-quartic-vertex.md) with cutoff $\Lambda = 1$. Let $K_d = S_{d-1}/(2\pi)^d$, where $S_{d-1} = 2\pi^{d/2}/\Gamma(d/2)$ is the area of the unit sphere in $\mathbb{R}^d$; so $K_4 = 1/(8\pi^2)$.

One step of the renormalization group at scale factor $b = e^{\delta\ell}$ averages over the shell modes $e^{-\delta\ell} < |k| \le 1$, keeping the [one-loop shell contractions](one-loop-shell-contractions-of-the-o-n-quartic-vertex.md) (first order in $u$ for $r$, second order in $u$ at zero external momenta for $u$), and then rescales $k' = b k$ and $\hat\phi'(k') = b^{-(d+2)/2}\, \hat\phi_<(k'/b)$, which keeps the coefficient of $\frac{1}{2}|k'|^2$ equal to $\frac{1}{2}$ at this order. Dropping the second-order correction to $r$, the momentum-dependent terms and the new couplings that the shell average generates, and letting $\delta\ell \to 0$, the couplings satisfy, for $r > -1$,

$$
\frac{dr}{d\ell} = 2r + \frac{N+2}{6}\, K_d\, \frac{u}{1 + r},
\qquad
\frac{du}{d\ell} = \epsilon\, u - \frac{N+8}{6}\, K_d\, \frac{u^2}{(1 + r)^2}.
$$

The terms $2r$ and $\epsilon u$ are the scaling dimensions $y_r = 2$ and $y_u = 4 - d$ at the Gaussian fixed point. The other terms come from the shell contractions, through $\int_{e^{-\delta\ell} < |k| \le 1} \frac{d^d k}{(2\pi)^d} \frac{1}{(|k|^2 + r)^m} = \frac{K_d\, \delta\ell}{(1 + r)^m} + O(\delta\ell^2)$ for $m = 1, 2$.

As in the [shell contractions](one-loop-shell-contractions-of-the-o-n-quartic-vertex.md), the sources' couplings $u$ (Kardar) and $g$ (Tong) are $u/4!$ here, Tong's $\mu^2$ is $r$, and Kardar's $K$ and $\Lambda$ are $1$; Kardar writes $S_d$ for the area $S_{d-1}$ of the unit sphere, and Tong, working to first order in $\epsilon$, replaces $K_d$ by $K_4$.

## Depends on

- [First-order momentum-shell recursion relations of the Landau–Ginzburg Hamiltonian](first-order-momentum-shell-recursion-relations.md): the shell average and the rescaling; its $t$, $K$ and $u$ are $r$, $1$ and $u/4!$ here.
- [One-loop shell contractions of the $O(N)$ quartic vertex](one-loop-shell-contractions-of-the-o-n-quartic-vertex.md): the contractions kept in each step.

## Proof depends on

- [One-loop shell contractions of the $O(N)$ quartic vertex](one-loop-shell-contractions-of-the-o-n-quartic-vertex.md): the corrections $\frac{N+2}{6}u\int G$ and $-\frac{N+8}{6}u^2\int G^2$.
- [Power counting at the Gaussian fixed point](gaussian-fixed-point-power-counting.md): the tree-level dimensions $y_r = 2$ and $y_u = 4 - d$ of the rescaling, $y_2$ and $y_4$ there.

## Sources

- M. Kardar, *Statistical Mechanics II: Statistical Physics of Fields*, MIT OpenCourseWare 8.334, Spring 2014, lecture notes: [Lecture 10](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec10/), §IV.E, eqs. (IV.40)–(IV.44) (rescaling and differential recursion relations at first order); [Lecture 11](https://ocw.mit.edu/courses/8-334-statistical-mechanics-ii-statistical-physics-of-fields-spring-2014/resources/mit8_334s14_lec11/), §IV.G, eqs. (IV.51)–(IV.54) (second order).
- D. Tong, [*Statistical Field Theory*](https://davidtong.org/pdfs/teaching/statistical-field-theory/sft.pdf), University of Cambridge lecture notes, Michaelmas Term 2017, §3.5, pp. 89–90 ($N = 1$), and §4.2.2, p. 110 (the $O(N)$ model in $d = 4 - \epsilon$).
