# Q-Wiener processes and cylindrical Wiener processes on a Hilbert space

A $Q$-Wiener process extends Brownian motion to a separable Hilbert space $U$ with trace-class covariance $Q$, while a cylindrical Wiener process generalizes space-time white noise via Hilbert–Schmidt enlargements when $\operatorname{Tr}(Q) = \infty$.

Let $U$ be a separable real Hilbert space with inner product $\langle \cdot, \cdot \rangle_U$, and let $Q \in \mathcal{L}(U)$ be a symmetric nonnegative-definite bounded linear operator.

1. When $\operatorname{Tr}(Q) < \infty$, a $U$-valued continuous adapted process $(W_t)_{t \ge 0}$ on a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ is a **$Q$-Wiener process** if $W_0 = 0$, $W$ has independent stationary increments, and for every $0 \le s < t$, $W_t - W_s$ is centered Gaussian on $U$ with covariance operator $(t - s) Q$, meaning $\mathbb{E}[\langle W_t - W_s, u \rangle_U \langle W_t - W_s, v \rangle_U] = (t - s)\langle Q u, v \rangle_U$ for all $u, v \in U$. Given an orthonormal eigenbasis $(e_k)_{k \ge 1}$ of $Q$ with eigenvalues $\lambda_k \ge 0$ ($\sum_k \lambda_k < \infty$), its coordinate projections $\beta_k(t) := \lambda_k^{-1/2}\langle W_t, e_k \rangle_U$ (for $\lambda_k > 0$) are independent standard real Brownian motions.
2. When $Q = I_U$ (or more generally $\operatorname{Tr}(Q) = \infty$), a **cylindrical Wiener process** on $U$ is defined on the Cameron–Martin subspace $U_0 := Q^{1/2}(U)$ (with inner product $\langle u, v \rangle_{U_0} := \langle Q^{-1/2} u, Q^{-1/2} v \rangle_U$) by choosing a larger separable Hilbert space $U_1 \supset U_0$ with a Hilbert–Schmidt embedding $J : U_0 \hookrightarrow U_1$, and taking a $Q_1$-Wiener process on $U_1$ with trace-class covariance $Q_1 := J J^* \in \mathcal{L}_1(U_1)$. For every $u \in U$, $t \mapsto \langle W_t, u \rangle$ is a real Gaussian process with covariance $\min(t, s)\langle Q u, u \rangle_U$.

## Depends on

- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Hilbert–Schmidt matrix](../../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md)
- [Positive operator on a real or complex inner product space](../../../../Analysis/operator-theory/bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Proof depends on

- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Hilbert–Schmidt matrix](../../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md)
- [Positive operator on a real or complex inner product space](../../../../Analysis/operator-theory/bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Sources

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Encyclopedia of Mathematics and its Applications 152, Cambridge University Press (2014), Chapter 4, Sections 4.1.1–4.1.2, [Cambridge](https://doi.org/10.1017/CBO9781107295513).
- W. Liu and M. Röckner, *Stochastic Partial Differential Equations: An Introduction*, Universitext, Springer (2015), Chapter 2, Sections 2.1 and 2.5, [Springer](https://doi.org/10.1007/978-3-319-22354-4).
