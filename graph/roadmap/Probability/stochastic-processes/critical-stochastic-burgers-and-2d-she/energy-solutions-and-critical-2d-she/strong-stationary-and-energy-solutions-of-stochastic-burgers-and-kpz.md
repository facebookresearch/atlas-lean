# Strong stationary and energy solutions of stochastic Burgers and KPZ

The Burgers and KPZ energy-solution notions are controlled processes whose zero-quadratic-variation drifts equal the renormalized quadratic functionals constructed from the process.

Fix $\lambda\in\mathbb{R}$, a space-time white noise $W$, a spatial white noise $\eta$, and $(u,A)\in\mathcal{Q}(W,\eta)$. The process $u$ is a **strong stationary solution** of

$$
du_t=\Delta u_t\,dt+\lambda\,\partial_xu_t^2\,dt+\sqrt{2}\,\partial_xdW_t,
\qquad u_0=\eta,
$$

when

$$
A_t(\varphi)=\lambda\left(\int_0^t\partial_xu_s^2\,ds\right)(\varphi)
$$

for every $\varphi\in\mathcal{S}(\mathbb{R})$. An **energy solution** satisfies the same identity for some pair $(u,A)\in\mathcal{Q}$, without fixing the probability space or driving noises.

For general $\nu,D>0$, the same drift identity with $(u,A)\in\mathcal{Q}_{\nu,D}(W,\eta)$ defines strong stationary and energy solutions of

$$
du_t=\nu\Delta u_t\,dt+\lambda\,\partial_xu_t^2\,dt
+\sqrt{D}\,\partial_xdW_t,
\qquad u_0=\sqrt{\frac{D}{2\nu}}\,\eta.
$$

Under the normalization map on the controlled-process page, $u$ is a strong stationary solution at parameters $(\nu,D,\lambda)$ if and only if $u^{\nu,D}$ is a normalized strong stationary solution with coupling $\lambda\sqrt{D/(2\nu^3)}$. For $\nu=\frac12$ and $D=1$, the coefficients used on [stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md), one has $u^{\nu,D}_t=u_{2t}$ and the normalized coupling is $2\lambda$.

For KPZ, let $\chi$ be $\mathcal{F}_0$-measurable with $\partial_x\chi=\eta$ and let $(h,B)\in\mathcal{Q}^{\mathrm{KPZ}}(W,\chi)$. Writing $u:=\partial_xh$, the process $h$ is a **strong almost-stationary solution** of

$$
dh_t=\Delta h_t\,dt+\lambda\bigl((\partial_xh_t)^2-\infty\bigr)\,dt
+\sqrt{2}\,dW_t,
\qquad h_0=\chi,
$$

when

$$
B_t(\varphi)=\lambda\left(\int_0^t u_s^{\diamond2}\,ds\right)(\varphi)
$$

for every test function $\varphi$. A **KPZ energy solution** satisfies the same identity for a pair $(h,B)\in\mathcal{Q}^{\mathrm{KPZ}}$ and also requires $\operatorname{law}(h_0)=\operatorname{law}(\chi)$.

## Depends on

- [Controlled-process classes for stochastic Burgers and KPZ](controlled-process-classes-for-burgers-and-kpz.md)
- [Construction and time regularity of the stationary Burgers nonlinearity](construction-and-time-regularity-of-the-burgers-nonlinearity.md)

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Definition 2.3, Section 2.2, and Remark 2.6, [AMS](https://doi.org/10.1090/jams/889).
