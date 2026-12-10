# Jacobi's complete integral theorem

A complete integral $S(q, \alpha, t)$ of the Hamilton–Jacobi equation with nondegenerate mixed Hessian generates a canonical transformation to $2n$ constants of motion, solving Hamilton's equations by algebraic inversion.

Let $U, V, \Omega \subseteq \mathbb{R}^n$ and $I \subseteq \mathbb{R}$ be nonempty open sets ($n \ge 1$), and let $H \in C^2(U \times \Omega \times I)$ be a time-dependent Hamiltonian on $U \times \Omega \subseteq T^*U$. A function $S \in C^2(U \times V \times I)$ is a **complete integral** of the Hamilton–Jacobi equation if:

1. $\left(q, \partial_q S(q, \alpha, t)\right) \in U \times \Omega$ and $S$ solves the Hamilton–Jacobi equation $\partial_t S + H(q, \partial_q S, t) = 0$ on $U \times V \times I$;
2. the $n \times n$ mixed Hessian matrix satisfies the nondegeneracy condition

$$
\det\!\left( \frac{\partial^2 S}{\partial q^i \partial \alpha_j}(q, \alpha, t) \right)_{1 \le i, j \le n} \ne 0 \qquad \text{for all } (q, \alpha, t) \in U \times V \times I.
$$

**Theorem (Jacobi).** Near any point $(q_0, \alpha_0, t_0) \in U \times V \times I$, the equations

$$
p_i = \frac{\partial S}{\partial q^i}(q, \alpha, t), \qquad \beta_j = \frac{\partial S}{\partial \alpha_j}(q, \alpha, t) \qquad (i, j = 1, \dots, n)
$$

implicitly define a local time-dependent canonical diffeomorphism $(q, p) \mapsto (\alpha, \beta)$ satisfying

$$
p_i\,dq^i - H\,dt = -\beta_j\,d\alpha_j + dS = \alpha_j\,d\beta_j + d\!\left(S - \alpha_j \beta_j\right).
$$

Along every solution $(q(t), p(t))$ of Hamilton's equations lying in this neighborhood, both $\alpha(t)$ and $\beta(t)$ are constant in time; conversely, solving $\beta_j = \frac{\partial S}{\partial \alpha_j}(q, \alpha, t)$ locally for $q(t)$ at fixed constants $(\alpha, \beta)$ and setting $p_i(t) = \frac{\partial S}{\partial q^i}(q(t), \alpha, t)$ produces the general local solution of Hamilton's equations.

In the autonomous case $H = H(q, p)$ with separated ansatz $S(q, \alpha, t) = W(q, \alpha) - E(\alpha)t$, the time-independent Hamilton–Jacobi equation $H(q, \partial_q W) = E(\alpha)$ yields the generating function for action–angle coordinates of Liouville-integrable systems.

## Depends on

- [Geometric Hamilton–Jacobi theorem](hamilton-jacobi-equation-and-lagrangian-submanifolds.md)

## Proof depends on

- [Geometric Hamilton–Jacobi theorem](hamilton-jacobi-equation-and-lagrangian-submanifolds.md)

## Sources

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989. https://doi.org/10.1007/978-1-4757-2063-1, Chapter 9, §47 (Jacobi's theorem and complete integrals of the Hamilton–Jacobi equation).
- R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley / AMS Chelsea Publishing, 1978. https://doi.org/10.1090/chel/364, Chapter 5, §5.2, the discussion of complete integrals after Definition 5.2.17, pp. 389–390 (with $p = \partial W/\partial q$, $P = -\partial W/\partial Q$).
