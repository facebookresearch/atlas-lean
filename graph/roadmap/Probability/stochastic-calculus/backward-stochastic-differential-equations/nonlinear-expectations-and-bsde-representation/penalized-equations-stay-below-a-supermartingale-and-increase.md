# Penalized equations stay below a supermartingale and increase

Let $B$ be a real Brownian motion with augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$, let $\mu > 0$, and let $\mathcal{E}$ be an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) that is *dominated by $\mathcal{E}_\mu$*, $\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta \in L^2(\Omega, \mathcal{F}_T, P)$, and *translation invariant*, $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, $X \in L^2(\Omega, \mathcal{F}_T, P)$ and $\eta \in L^2(\Omega, \mathcal{F}_t, P)$; here $\mathcal{E}_\mu$ is the [g-expectation](g-expectation.md) of the driver $\mu |z|$.

Let $(Y_t)$ be a continuous $\mathcal{E}$-supermartingale with $E[\sup_{t \le T} |Y_t|^2] < \infty$, that is $Y_s \ge \mathcal{E}[Y_t \mid \mathcal{F}_s]$ for $s \le t$. For $n \ge 1$ let $y^{(n)}$ be the continuous solution, given by [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md) with the Lipschitz function $f(s, y) = n(Y_s - y)$, of

$$
y^{(n)}(t) = \mathcal{E}\Big[ Y_T + \int_t^T n \big( Y_s - y^{(n)}(s) \big) \, ds \;\Big|\; \mathcal{F}_t \Big] .
$$

**Theorem.** For all $n \ge 1$ and $t \in [0, T]$, almost surely $y^{(n)}(t) \le y^{(n+1)}(t) \le Y_t$. Hence $y^{(n)}$ increases to a limit $Y^0 \le Y$.

*Proof sketch (from the source).* *Below $Y$.* For $\delta > 0$ let $\sigma = \inf\{t : y^{(n)}(t) \ge Y_t + \delta\} \wedge T$ and $\tau = \inf\{t \ge \sigma : y^{(n)}(t) \le Y_t\}$. If $P(\sigma < T) > 0$, then on $[\sigma, \tau]$ the integrand $n(Y - y^{(n)})$ is non-positive, so time consistency at stopping times and monotonicity give $y^{(n)}(\sigma)$ $\le \mathcal{E}[y^{(n)}(\tau) \mid \mathcal{F}_\sigma]$ $\le \mathcal{E}[Y_\tau \mid \mathcal{F}_\sigma] \le Y_\sigma$ by optional sampling, contradicting $y^{(n)}(\sigma) \ge Y_\sigma + \delta$ on $\{\sigma < T\}$. *Increase.* The equation for $y^{(n+1)}$ is that for $y^{(n)}$ with the extra non-negative term $\varphi(s) = Y_s - y^{(n+1)}(s) \ge 0$ in the integrand, so the comparison theorem gives $y^{(n+1)} \ge y^{(n)}$.

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations.
- [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md): the penalized equations.
- [g-expectation](g-expectation.md): the expectation $\mathcal{E}_\mu$ that dominates $\mathcal{E}$.

## Proof depends on

- [Existence and uniqueness for backward equations under F-expectations](existence-and-uniqueness-for-backward-equations-under-f-expectations.md): continuity of $y^{(n)}$.
- [Comparison for backward equations under F-expectations](comparison-for-backward-equations-under-f-expectations.md): comparison under a nonnegative additive change of driver.
- [Supermartingales under dominated F-expectations](supermartingales-under-dominated-f-expectations.md): optional sampling for $\mathcal{E}$-supermartingales (part 2).
- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): time consistency and monotonicity.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 6, proof of Theorem 6.3, Lemma 6.2 and the monotonicity of $(y^{(n)})$ that follows it.
