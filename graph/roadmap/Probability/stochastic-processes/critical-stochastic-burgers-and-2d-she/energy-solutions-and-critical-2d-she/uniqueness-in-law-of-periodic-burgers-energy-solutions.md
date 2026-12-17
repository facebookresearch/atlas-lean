# Uniqueness in law of periodic stochastic Burgers energy solutions

Stationary energy solutions of the stochastic Burgers equation on the circle are unique in law, and strong stationary solutions are logarithmic derivatives of the periodic multiplicative stochastic heat solution.

Let $\mathbb{T}:=\mathbb{R}/\mathbb{Z}$. A periodic space-time white noise $W$ has trajectories in $C(\mathbb{R}_+,\mathcal{S}'(\mathbb{T}))$ and, for every $\varphi\in C^\infty(\mathbb{T})$, $W_t(\varphi)$ is a Brownian motion with variance $t\|\varphi\|_{L^2(\mathbb{T})}^2$. A mean-zero periodic spatial white noise $\eta$ is centered Gaussian with

$$
\mathbb{E}[\eta(\varphi)\eta(\psi)]
=\langle\Pi_0\varphi,\Pi_0\psi\rangle_{L^2(\mathbb{T})},
\qquad
\Pi_0\varphi:=\varphi-\int_{\mathbb{T}}\varphi(x)\,dx.
$$

Periodic controlled processes are defined as on the line after replacing $\mathcal{S}(\mathbb{R})$ by $C^\infty(\mathbb{T})$, $\mathcal{S}'(\mathbb{R})$ by $\mathcal{S}'(\mathbb{T})$, and both noises by their periodic counterparts. Thus the forward decomposition is

$$
u_t(\varphi)=u_0(\varphi)+\int_0^t u_s(\Delta\varphi)\,ds
+A_t(\varphi)-\sqrt2\,W_t(\partial_x\varphi),
$$

$A(\varphi)$ has zero Russo–Vallois quadratic variation, and the corresponding decomposition holds after time reversal. The periodic quadratic drift is obtained by adapting the mollified construction to periodic convolution. Strong stationary and energy solutions are then defined by

$$
A_t(\varphi)=\lambda\left(\int_0^t\partial_xu_s^2\,ds\right)(\varphi)
$$

with, respectively, fixed or unspecified probability space and driving noises.

**Theorem (periodic Burgers uniqueness).** Let $W$ and $\eta$ be periodic noises as above. The strong stationary solution of

$$
du_t=\Delta u_t\,dt+\lambda\,\partial_xu_t^2\,dt
+\sqrt2\,\partial_xdW_t,
\qquad u_0=\eta,
$$

is unique up to indistinguishability. For $\lambda\neq0$,

$$
u_t=\lambda^{-1}\partial_x\log Z_t,
$$

where $Z$ is the unique solution of

$$
dZ_t=\Delta Z_t\,dt+\sqrt2\lambda Z_t\,dW_t,
\qquad Z_0=e^{\lambda I\eta},
$$

and the mean-zero primitive $I\eta$ is specified by

$$
\mathcal{F}_{\mathbb{T}}(I\eta)(k)
=(2\pi i k)^{-1}\mathcal{F}_{\mathbb{T}}\eta(k)
\quad(k\in\mathbb{Z}\setminus\{0\}),
\qquad
\mathcal{F}_{\mathbb{T}}(I\eta)(0)=0.
$$

Consequently, any two periodic energy solutions have the same law.

## Depends on

- [Controlled-process classes for stochastic Burgers and KPZ](controlled-process-classes-for-burgers-and-kpz.md)
- [Strong stationary and energy solutions of stochastic Burgers and KPZ](strong-stationary-and-energy-solutions-of-stochastic-burgers-and-kpz.md)

## Proof depends on

- [Itô trick and Kipnis–Varadhan inequality for controlled processes](ito-trick-and-kipnis-varadhan-for-controlled-processes.md)

## Expansion

Add the periodic construction of the quadratic Burgers drift and its time regularity, and the periodic Cole–Hopf map with the remainder estimates of Lemmas A.1–A.3. These are the missing prerequisites for the proof in Appendix A.

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Section 2.3, Theorem 2.13, and Appendix A, [AMS](https://doi.org/10.1090/jams/889).
