# Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method

Because a stochastic convolution $W_A^\Phi(t) = \int_0^t S(t - s)\Phi(s)\,dW_s$ is generally not a martingale, the Da Prato–Kwapień–Zabczyk factorization method expresses it as a Riemann–Liouville fractional integral of an auxiliary stochastic integral to prove path continuity and $L^p$ maximal estimates.

Let $(S(t))_{t \ge 0}$ be a $C_0$-semigroup on a separable Hilbert space $H$ with infinitesimal generator $A$, let $(W_t)_{t \in [0, T]}$ be a $Q$-Wiener or cylindrical Wiener process with $U_0 = Q^{1/2}(U)$, and let $\Phi : [0, T] \times \Omega \to L_2(U_0, H)$ be predictable. Define the **stochastic convolution**

$$
W_A^\Phi(t) := \int_0^t S(t - s) \Phi(s)\, dW_s, \qquad t \in [0, T].
$$

**Theorem (Factorization formula and continuity of stochastic convolutions).** Suppose there exist $\alpha \in (0, 1/2)$ and $p > \max(2, 1/\alpha)$ such that the auxiliary process $Y_\alpha(s) := \int_0^s (s - r)^{-\alpha} S(s - r) \Phi(r)\,dW_r$ satisfies $\int_0^T \mathbb{E}[\|Y_\alpha(s)\|_H^p]\,ds < \infty$ (in particular, this holds when $\sup_{t \in [0, T]} \mathbb{E}\bigl[\bigl(\int_0^t (t - s)^{-2\alpha} \|S(t - s)\Phi(s)\|_{L_2(U_0, H)}^2\,ds\bigr)^{p/2}\bigr] < \infty$). Then:

1. *(Factorization identity, via the stochastic Fubini theorem and the Euler beta identity $\int_r^t (t - s)^{\alpha - 1}(s - r)^{-\alpha}\,ds = \frac{\pi}{\sin(\pi\alpha)}$.)* Almost surely for every $t \in [0, T]$,

$$
W_A^\Phi(t) = \frac{\sin(\pi \alpha)}{\pi} \int_0^t (t - s)^{\alpha - 1} S(t - s) Y_\alpha(s)\, ds.
$$

2. *(Path continuity and maximal bound.)* The stochastic convolution $W_A^\Phi$ admits a version with continuous trajectories in $C([0, T], H)$, and there exists a constant $C(\alpha, p, T, S) < \infty$ such that

$$
\mathbb{E}\!\left[\sup_{0 \le t \le T} \|W_A^\Phi(t)\|_H^p\right] \le C(\alpha, p, T, S)\, \mathbb{E}\!\left[\int_0^T \|Y_\alpha(s)\|_H^p\, ds\right].
$$

## Depends on

- [Hilbert-space stochastic integral, Itô isometry, and Burkholder–Davis–Gundy inequality](hilbert-space-ito-isometry-and-bdg-inequality.md)
- [Hille–Yosida generation theorem](../../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)

## Proof depends on

- [Hilbert-space stochastic integral, Itô isometry, and Burkholder–Davis–Gundy inequality](hilbert-space-ito-isometry-and-bdg-inequality.md)
- [Hille–Yosida generation theorem](../../../markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)

## Sources

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge University Press (2014), Chapter 5, Section 5.3, Theorem 5.10 and Proposition 5.9, [Cambridge](https://doi.org/10.1017/CBO9781107295513).
- G. Da Prato, S. Kwapień, and J. Zabczyk, *Regularity of solutions of linear stochastic equations in Hilbert spaces*, Stochastics 23 (1987), 1–23, Theorem 2, [Taylor & Francis](https://doi.org/10.1080/17442508708833480).
