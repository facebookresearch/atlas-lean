# Kipnis–Varadhan resolvent approximation and martingale decomposition

For any mean-zero observable $V \in L^2(\mu) \cap \mathcal{H}_{-1}$ of a stationary ergodic reversible Markov process, the resolvent solutions $u_\lambda = (\lambda - \mathcal{L})^{-1} V$ converge in $\mathcal{H}_1$ as $\lambda \downarrow 0$ with $\lambda \|u_\lambda\|_{L^2(\mu)}^2 \to 0$, yielding an $L^2$-convergent martingale approximation of $\int_0^t V(X_s)\,ds$.

Let $(X_t)_{t \ge 0}$ be a stationary ergodic reversible Markov process on $(E, \mu)$ with self-adjoint generator $\mathcal{L} \le 0$ (whose spectral calculus on $[0, \infty)$ is obtained from the bounded self-adjoint resolvent $(1 - \mathcal{L})^{-1}$), and let $V \in L^2_0(\mu)$ satisfy $\|V\|_{-1} < \infty$. For every $\lambda > 0$, set $u_\lambda := (\lambda - \mathcal{L})^{-1} V \in \mathcal{D}(\mathcal{L})$ and define the Dynkin martingale

$$
M^\lambda_t := u_\lambda(X_t) - u_\lambda(X_0) - \int_0^t \mathcal{L} u_\lambda(X_s)\, ds = u_\lambda(X_t) - u_\lambda(X_0) + \int_0^t V(X_s)\, ds - \lambda \int_0^t u_\lambda(X_s)\, ds.
$$

**Lemma (Resolvent convergence and martingale approximation).** As $\lambda, \lambda' \downarrow 0$:

1. $\lim_{\lambda \downarrow 0} \lambda \|u_\lambda\|_{L^2(\mu)}^2 = 0$;
2. $\lim_{\lambda, \lambda' \downarrow 0} \|u_\lambda - u_{\lambda'}\|_1 = 0$ and $\lim_{\lambda \downarrow 0} \|u_\lambda\|_1^2 = \|V\|_{-1}^2$;
3. for every $T > 0$, $(M^\lambda_t)_{t \in [0, T]}$ converges in $L^2(\mathbb{P}_\mu)$ uniformly in $t \in [0, T]$ to a square-integrable martingale $(M_t)_{t \ge 0}$ with stationary increments and variance $\mathbb{E}_\mu[M_t^2] = 2 t \|V\|_{-1}^2$, such that the remainder $R_t := \int_0^t V(X_s)\,ds - M_t$ satisfies

$$
\lim_{t \to \infty} \frac{1}{t} \mathbb{E}_\mu\bigl[R_t^2\bigr] = 0.
$$

## Depends on

- [Dirichlet-form Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ of a reversible Markov process](reversible-markov-process-h1-and-h-minus-1-spaces.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Proof depends on

- [Dirichlet-form Hilbert spaces $\mathcal{H}_1$ and $\mathcal{H}_{-1}$ of a reversible Markov process](reversible-markov-process-h1-and-h-minus-1-spaces.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Sources

- C. Kipnis and S. R. S. Varadhan, *Central limit theorem for additive functionals of reversible Markov processes and applications to simple exclusions*, Comm. Math. Phys. 104 (1986), 1–19, Section 1, Lemmas 1.1–1.5, [Springer](https://doi.org/10.1007/BF01210789).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 2, Section 2.4, Theorem 2.7, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
