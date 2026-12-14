# Construction and time regularity of the stationary Burgers nonlinearity

For every process controlled by the stationary Ornstein–Uhlenbeck process, time-integrated renormalized mollified squares converge independently of the mollifier; after testing, the limit is locally Hölder continuous in time with every exponent below $3/4$, and its spatial derivative defines the Burgers drift.

**Proposition (quadratic drift at general parameters).** Let $\nu,D>0$ and $(u,A)\in\mathcal{Q}_{\nu,D}$. If $\rho\in L^1(\mathbb{R})\cap L^2(\mathbb{R})$ satisfies $\int_{\mathbb{R}}\rho(x)\,dx=1$ and $\rho^N:=N\rho(N\,\cdot)$, then for every $\varphi\in\mathcal{S}(\mathbb{R})$ the processes

$$
\int_0^t(u_s*\rho^N)^2(-\partial_x\varphi)\,ds
$$

converge uniformly on compact time intervals in probability to a limit denoted by

$$
\left(\int_0^t\partial_xu_s^2\,ds\right)(\varphi).
$$

The limit does not depend on $\rho$.

Now let $(u,A)\in\mathcal{Q}$ and let $(\rho_N)_{N \geq 1} \subset L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ be an approximate identity: $\sup_N \|\rho_N\|_{L^1} < \infty$, $\widehat{\rho_N}(0) = 1$, and $\widehat{\rho_N}(\xi) \to 1$ for every $\xi \in \mathbb{R}$.

**Proposition (construction and time regularity of the quadratic drift).** For every $\varphi \in \mathcal{S}(\mathbb{R})$, $T > 0$, and $p \geq 1$, the processes

$$
\int_0^t \left[(u_s * \rho_N)^2 - \|\rho_N\|_{L^2}^2\right](\varphi)\,ds,
\qquad 0 \leq t \leq T,
$$

converge in $L^p$, uniformly in $t$, to a limit denoted by

$$
\left(\int_0^t u_s^{\diamond 2}\,ds\right)(\varphi).
$$

The limit is independent of the approximate identity. If $\rho_N(x) = N\rho(Nx)$ for a Schwartz function $\rho$ with $\widehat{\rho}(0) = 1$, then for every $\alpha < 3/4$ and $p > 0$ the convergence holds in $L^p(\Omega; C^\alpha([0,T]))$. In particular,

$$
\left(\int_0^t \partial_x u_s^2\,ds\right)(\varphi)
:=
\left(\int_0^t u_s^{\diamond 2}\,ds\right)(-\partial_x\varphi)
$$

defines the distributional quadratic drift of the normalized stochastic Burgers equation.

## Depends on

- [Controlled-process classes for stochastic Burgers and KPZ](controlled-process-classes-for-burgers-and-kpz.md)

## Proof depends on

- [Itô trick and Kipnis–Varadhan inequality for controlled processes](ito-trick-and-kipnis-varadhan-for-controlled-processes.md)

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Propositions 2.2 and 3.15 and Corollary 3.17, [AMS](https://doi.org/10.1090/jams/889).
