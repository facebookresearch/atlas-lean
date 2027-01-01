# Decomposition of F-expectation supermartingales

Let $B$ be a Brownian motion with augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$, let $\mu > 0$, and let $\mathcal{E}_\mu$ be the [g-expectation](g-expectation.md) of the driver $g(t, y, z) = \mu |z|$. Let $\mathcal{E}$ be an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) that is *dominated by $\mathcal{E}_\mu$*, $\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta \in L^2(\Omega, \mathcal{F}_T, P)$, and *translation invariant*, $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, $X \in L^2(\Omega, \mathcal{F}_T, P)$ and $\eta \in L^2(\Omega, \mathcal{F}_t, P)$. Write $L^2_{\mathcal{F}}(0, T)$ for the space of progressive processes $(X_t)_{0 \le t \le T}$ with $E \int_0^T X_t^2 \, dt < \infty$. A process $(Y_t)$ in $L^2_{\mathcal{F}}(0, T)$ is an *$\mathcal{E}$-martingale* (*supermartingale*, *submartingale*) if $Y_s = \mathcal{E}[Y_t \mid \mathcal{F}_s]$ (respectively $\ge$, $\le$) for all $s \le t$.

**Theorem.** Let $(Y_t)$ be a continuous $\mathcal{E}$-supermartingale with $E[\sup_{t \le T} |Y_t|^2] < \infty$. Then there is a continuous increasing adapted process $A$ in $L^2_{\mathcal{F}}(0, T)$ with $A_0 = 0$ such that $Y + A$ is an $\mathcal{E}$-martingale.

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): the g-expectation $\mathcal{E}_\mu$.

*Proof outline (from the source).* Let $y^{(n)}$ be the penalized solutions with $f(s, y) = n(Y_s - y)$ and $A^{(n)}(t) = n \int_0^t (Y_s - y^{(n)}(s)) \, ds$, a continuous increasing process with $A^{(n)}(0) = 0$. The $y^{(n)}$ increase to a limit below $Y$, and the representing pairs $(g^{(n)}, z^{(n)})$ and $A^{(n)}_T$ are bounded in $L^2$ uniformly in $n$; this forces $y^{(n)} \uparrow Y$. The limit of the penalized equations then writes $Y_t = Y_T + \int_t^T g(s) \, ds + A_T - A_t - \int_t^T z(s) \, dB_s$ with an increasing $A$, $z^{(n)} \to z$ and $A^{(n)}(t) \to A(t)$ in $L^2$. Passing to the limit in $y^{(n)}(t)$ $= \mathcal{E}[Y_T + A^{(n)}_T - A^{(n)}_t \mid \mathcal{F}_t]$ by the $L^2$ continuity of conditional $\mathcal{E}$-expectations gives $Y_t = \mathcal{E}[Y_T + A_T - A_t \mid \mathcal{F}_t]$, so $Y + A$ is an $\mathcal{E}$-martingale by translation invariance.

## Proof depends on

- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): time consistency and monotonicity of conditional $\mathcal{E}$-expectations.
- [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md): existence, uniqueness and continuity of the penalized solutions.
- [Penalized equations stay below a supermartingale and increase](penalized-equations-stay-below-a-supermartingale-and-increase.md): $y^{(n)} \le y^{(n+1)} \le Y$.
- [F-expectation martingales solve dominated backward equations](f-expectation-martingales-solve-dominated-backward-equations.md): the pairs $(g^{(n)}, z^{(n)})$ with $|g^{(n)} - g^{(m)}| \le \mu |z^{(n)} - z^{(m)}|$.
- [Uniform bounds for penalized equations](uniform-bounds-for-penalized-equations.md): the $L^2$ bounds uniform in $n$.
- [Penalized equations converge to the supermartingale](penalized-equations-converge-to-the-supermartingale.md): $y^{(n)} \uparrow Y$, the form of the limit with an increasing $A$, and the $L^2$ convergence of $z^{(n)}$, $g^{(n)}$ and $A^{(n)}(t)$.
- [Conditional domination of F-expectations](conditional-domination-of-f-expectations.md): the $L^2$ continuity of conditional $\mathcal{E}$-expectations (part 4).

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 5, Definition 5.1, and Section 6, Theorems 6.1–6.3 with Lemmas 6.1–6.3, and Lemma 4.6.
