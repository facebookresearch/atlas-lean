# Girsanov's formula adds a bounded drift to a uniformly elliptic martingale problem

Fix $d \ge 1$ and use the notation of the [Stroock–Varadhan martingale problem](stroock-varadhan-diffusion-martingale-problem.md). Let $a : [0, \infty) \times \mathbb R^d \to \mathcal S_+^d$ be Borel measurable, and suppose there are constants $0 < \lambda \le \Lambda$ with

$$
\lambda |\xi|^2 \le \langle \xi, a(t, y)\, \xi \rangle \le \Lambda |\xi|^2 \qquad \text{for all } (t, y) \in [0, \infty) \times \mathbb R^d,\ \xi \in \mathbb R^d .
$$

Let $b : [0, \infty) \times \mathbb R^d \to \mathbb R^d$ be bounded and Borel measurable, and fix $(s, x) \in [0, \infty) \times \mathbb R^d$.

1. If the martingale problem for $(0, a)$ starting at $(s, x)$ has a solution, then so does the martingale problem for $(b, a)$ starting at $(s, x)$.
2. If the martingale problem for $(0, a)$ starting at $(s, x)$ has at most one solution, then so does the martingale problem for $(b, a)$ starting at $(s, x)$.

In particular, if the martingale problem for $(0, a)$ has exactly one solution from every starting point, so does the martingale problem for $(b, a)$. No continuity of $a$ or $b$ is assumed.

## Depends on

- [Stroock–Varadhan martingale problem for multidimensional diffusions](stroock-varadhan-diffusion-martingale-problem.md)

## Proof depends on

- [Girsanov–Meyer theorem for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/girsanov-theorem-for-continuous-local-martingales.md)
- [Novikov and Kazamaki criteria for uniform integrability of stochastic exponentials](../continuous-semimartingales-bdg-and-girsanov/novikov-and-kazamaki-martingale-criteria.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Extension of consistent measures on the canonical filtration of continuous paths](../../../foundations/consistent-measures-on-continuous-path-space.md)

## Expansion

A proof page must establish:

- Under a solution $\mathbb P$ for $(0, a)$ from $(s, x)$, the process $Y_t = X_{t \vee s} - x$ is a continuous local martingale with $\langle Y^i, Y^j \rangle_t = \int_s^{t \vee s} a_{ij}(r, X_r)\, dr$ (from the martingale problem with test functions equal to $y_i$ and $y_i y_j$ on large balls, and stopping).
- With $c = a^{-1} b$, which is bounded because $a \ge \lambda I$ and $b$ is bounded, the local martingale $L_t = \int_s^{t \vee s} \langle c(r, X_r), dY_r \rangle$ has $\langle L \rangle_t = \int_s^{t \vee s} \langle b, a^{-1} b \rangle(r, X_r)\, dr \le K (t - s)^+$, so $\mathcal E(L)$ is a martingale by Novikov's criterion on every finite horizon. The measures $d\mathbb Q_t = \mathcal E(L)_t\, d\mathbb P$ on $\mathcal B_t$ are consistent and extend to a probability measure $\mathbb Q$ on $\mathcal B_\infty$.
- By Girsanov's theorem, $Y_t - \langle Y, L \rangle_t = Y_t - \int_s^{t \vee s} b(r, X_r)\, dr$ is a continuous $\mathbb Q$-local martingale with the same brackets, and Itô's formula turns this into the martingale problem for $(b, a)$ under $\mathbb Q$. This proves item 1.
- For item 2, run the same construction backwards: from a solution $\mathbb Q$ for $(b, a)$, the density $\mathcal E(-\tilde L)_t$ with $\tilde L_t = \int_s^{t \vee s} \langle c(r, X_r), dY_r - b(r, X_r)\, dr \rangle$ gives a solution $\mathbb P$ for $(0, a)$, and $\mathbb Q$ is recovered from $\mathbb P$ by the density of the previous step. Two solutions for $(b, a)$ thus give the same $\mathbb P$, hence coincide.

## Sources

- S. R. S. Varadhan, *Stochastic Processes*, lecture notes, Courant Institute of Mathematical Sciences, New York University, Fall 2000, <https://math.nyu.edu/~varadhan/processes.html>, Chapter 4 (<https://math.nyu.edu/~varadhan/processes/chapter5.3.pdf>), Section 4.7, Remark 4.15 (p. 68: for $a$ with uniform upper and lower bounds on its eigenvalues and bounded $b$, existence or uniqueness for zero drift passes to drift $b$ by Girsanov's formula, however it was proved); and Chapter 3 (<https://math.nyu.edu/~varadhan/processes/sect5.pdf>), Section 3.7, pp. 45 to 46 (the case $a = I$, where the density and its inverse carry solutions back and forth).
