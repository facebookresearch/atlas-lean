# The RVU property

An online learning algorithm $A$ on the simplex $\Delta_n$ has the RVU
property ("regret bounded by variation in utilities") with parameters $\alpha$, $\beta$ and
$\gamma$ when $\alpha > 0$, $0 < \beta \le \gamma$, and for every loss sequence $\ell$, every $T$
and every mixed strategy $u \in \Delta_n$, its regret against $u$ over the rounds $1, \dots, T$
satisfies $\sum_{t=1}^{T} \langle \ell_t, x_t - u \rangle \le \alpha + \beta V_T - \gamma M_T$,
where $x_t$ is `A.play ℓ t`, $V_T = \sum_{t=1}^{T} \lVert \ell_t - \ell_{t-1} \rVert_\infty^2$,
$M_T = \sum_{t=1}^{T} \lVert x_t - x_{t-1} \rVert_1^2$, $\lVert v \rVert_\infty = \max_i |v_i|$
and $\lVert v \rVert_1 = \sum_i |v_i|$.

## Sources

- introduced here, for the RVU property of V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning in Games*, NeurIPS 2015, arXiv:1507.00407v5, Definition 3, which is stated there for vanishing-regret algorithms, utilities and a pair of dual norms.
