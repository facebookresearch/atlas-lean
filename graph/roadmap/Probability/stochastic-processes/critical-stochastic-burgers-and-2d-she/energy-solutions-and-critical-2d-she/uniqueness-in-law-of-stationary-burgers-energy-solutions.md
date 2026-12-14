# Uniqueness in law of stationary energy solutions to the stochastic Burgers equation

Stationary energy solutions of the one-dimensional stochastic Burgers equation are unique in law, and strong stationary solutions are distributional logarithmic derivatives of the unique multiplicative stochastic heat solution.

Let $\lambda \in \mathbb{R} \setminus \{0\}$, let $W$ be space-time white noise, and let $\eta$ be spatial white noise. Consider the stochastic Burgers equation on $\mathbb{R}$

$$
du_t = \Delta u_t\,dt + \lambda\,\partial_x u_t^2\,dt + \sqrt{2}\,\partial_x dW_t,
\qquad u_0 = \eta.
$$

**Theorem (uniqueness of stationary Burgers energy solutions).** The strong stationary solution is unique up to indistinguishability. For every $\sigma \in C_c^\infty(\mathbb{R})$ with $\sigma \geq 0$ and $\int_{\mathbb{R}} \sigma(x)\,dx = 1$, it is given by

$$
u_t = \lambda^{-1}\partial_x\log Z_t^{(\sigma)},
$$

where $Z^{(\sigma)}$ is the unique solution of

$$
dZ_t^{(\sigma)} = \Delta Z_t^{(\sigma)}\,dt
+ \sqrt{2}\lambda Z_t^{(\sigma)}\,dW_t,
\qquad
Z_0^{(\sigma)}(x) = \exp\!\left(\lambda\eta(\Theta_x^{(\sigma)})\right),
$$

and

$$
\Theta_x^{(\sigma)}(z)
:= \mathbf{1}_{(-\infty,x]}(z) - \int_z^\infty \sigma(y)\,dy.
$$

Consequently, any two stationary energy solutions have the same law in $C(\mathbb{R}_+,\mathcal{S}'(\mathbb{R}))$.

**Periodic variant.** Let $\mathbb{T}:=\mathbb{R}/\mathbb{Z}$ and let $W$ be periodic space-time white noise, so $W_t(\varphi)$ is a Brownian motion with variance $t\|\varphi\|_{L^2(\mathbb{T})}^2$ for every $\varphi\in C^\infty(\mathbb{T})$. Let $\eta$ be mean-zero periodic spatial white noise, characterized by

$$
\mathbb{E}[\eta(\varphi)\eta(\psi)]
=\langle\Pi_0\varphi,\Pi_0\psi\rangle_{L^2(\mathbb{T})},
\qquad
\Pi_0\varphi:=\varphi-\int_{\mathbb{T}}\varphi(x)\,dx.
$$

The strong stationary solution of

$$
du_t=\Delta u_t\,dt+\lambda\,\partial_xu_t^2\,dt+\sqrt{2}\,\partial_xdW_t,
\qquad u_0=\eta,
$$

is unique up to indistinguishability. If $\lambda\neq0$, then

$$
u_t=\lambda^{-1}\partial_x\log Z_t,
$$

where $Z$ is the unique solution of

$$
dZ_t=\Delta Z_t\,dt+\sqrt{2}\lambda Z_t\,dW_t,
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

Any two periodic energy solutions have the same law.

## Remarks

The source's claims beyond the statement above. “A direct corollary of our results is the proof of the weak KPZ universality conjecture for all the models in the literature which have been shown to converge to energy solutions.” (Gubinelli–Perkowski 2018, Section 1). It also concludes: “Therefore, the combination of [GJ14] with our uniqueness result proves the weak KPZ universality conjecture for a wide class of particle systems.” (Remark 2.8). The [second-order Boltzmann–Gibbs principle and existence of energy solutions](second-order-boltzmann-gibbs-principle-and-energy-existence.md) records the convergence input from Gonçalves–Jara.

## Depends on

- [Controlled processes and energy-solution notions for stochastic Burgers and KPZ](controlled-processes-and-energy-solution-notions.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Mollified Cole–Hopf map from stationary Burgers solutions to the stochastic heat equation](mollified-cole-hopf-map-from-burgers-to-the-stochastic-heat-equation.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Theorems 2.4 and 2.13, [AMS](https://doi.org/10.1090/jams/889).
