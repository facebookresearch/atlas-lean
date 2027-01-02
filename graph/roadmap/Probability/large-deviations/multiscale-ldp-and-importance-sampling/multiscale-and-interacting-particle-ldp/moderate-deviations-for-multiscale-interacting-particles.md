# Moderate deviations principle for multiscale interacting particle systems

Between the law of large numbers and the large deviations regime, centered empirical fluctuations of a one-dimensional fully coupled slow–fast weakly interacting particle system satisfy a moderate deviations principle in a weighted negative Sobolev path space at speed $a(N)^{-2}$.

Let $T > 0$, let $\delta = \delta(N) \downarrow 0$ as $N \to \infty$, and let $W^i, B^i$ ($i = 1, \dots, N$) be independent standard one-dimensional Brownian motions. Let $b, c, \sigma, f, g, \tau_1, \tau_2 : \mathbb{R} \times \mathbb{R} \times \mathcal{P}_2(\mathbb{R}) \to \mathbb{R}$, where $\mathcal{P}_2(\mathbb{R})$ carries the $2$-Wasserstein metric, and consider the fully coupled slow–fast weakly interacting particle system

$$
\begin{aligned}
dX^{i,\delta,N}_t &= \Bigl[\tfrac{1}{\delta}\, b(\Xi^i_t) + c(\Xi^i_t)\Bigr] dt + \sigma(\Xi^i_t)\, dW^i_t, \\
dY^{i,\delta,N}_t &= \tfrac{1}{\delta}\Bigl[\tfrac{1}{\delta}\, f(\Xi^i_t) + g(\Xi^i_t)\Bigr] dt + \tfrac{1}{\delta}\bigl[\tau_1(\Xi^i_t)\, dW^i_t + \tau_2(\Xi^i_t)\, dB^i_t\bigr],
\end{aligned}
$$

with $\Xi^i_t := (X^{i,\delta,N}_t, Y^{i,\delta,N}_t, \mu^{\delta,N}_t)$, $(X^{i,\delta,N}_0, Y^{i,\delta,N}_0) = (\eta^x, \eta^y) \in \mathbb{R}^2$, and $\mu^{\delta,N}_t = \frac{1}{N}\sum_{i=1}^N \delta_{X^{i,\delta,N}_t}$. For $x \in \mathbb{R}$ and $\mu \in \mathcal{P}_2(\mathbb{R})$ let $\pi(dy; x, \mu)$ be the unique invariant probability measure of $\mathcal{L}_{x,\mu}\varphi(y) = f(x, y, \mu)\varphi'(y) + \frac{1}{2}(\tau_1^2 + \tau_2^2)(x, y, \mu)\varphi''(y)$, let $\Phi$ solve $\mathcal{L}_{x,\mu}\Phi(x, \cdot, \mu) = -b(x, \cdot, \mu)$ with $\int_{\mathbb{R}} \Phi(x, y, \mu)\,\pi(dy; x, \mu) = 0$, and set

$$
\bar{\gamma}(x, \mu) = \int_{\mathbb{R}} \bigl[b\,\partial_x \Phi + g\,\partial_y \Phi + \sigma \tau_1\,\partial_x \partial_y \Phi + c\bigr](x, y, \mu)\,\pi(dy; x, \mu), \qquad \bar{D}(x, \mu) = \int_{\mathbb{R}} \bigl[b\,\Phi + \sigma \tau_1\,\partial_y \Phi + \tfrac{1}{2}\sigma^2\bigr](x, y, \mu)\,\pi(dy; x, \mu).
$$

Let $\bar{\mu}_t = \mathcal{L}(\bar{X}_t)$, where $d\bar{X}_t = \bar{\gamma}(\bar{X}_t, \mathcal{L}(\bar{X}_t))\,dt + \sqrt{2\bar{D}(\bar{X}_t, \mathcal{L}(\bar{X}_t))}\,d\bar{W}_t$, $\bar{X}_0 = \eta^x$, for a standard Brownian motion $\bar{W}$. Let $(a(N))_{N \ge 1}$ be a positive moderate-deviation scaling sequence satisfying

$$
a(N) \to 0, \qquad a(N)\sqrt{N} \to \infty, \qquad \text{and } \exists\, \rho \in (0, 1),\; \lambda \in (0, \infty) \text{ such that } a(N)\sqrt{N}\,\delta(N)^\rho \to \lambda
$$

as $N \to \infty$. In particular $a(N)\sqrt{N}\,\delta(N) \to 0$. The source also allows $\lambda = \infty$; that case needs $a(N)\sqrt{N}\,\delta(N) \to 0$ as a further assumption. For $n \in \mathbb{N}$ let $\mathcal{S}_n$ be the completion of the space $\mathcal{S}$ of smooth $\varphi : \mathbb{R} \to \mathbb{R}$ with $|x|^j \varphi^{(k)}(x) \to 0$ as $|x| \to \infty$ for all $j, k \in \mathbb{N}$, under the norm $\|\varphi\|_n^2 = \sum_{k=0}^n \int_{\mathbb{R}} (1 + x^2)^{2n} |\varphi^{(k)}(x)|^2\,dx$, and let $\mathcal{S}_{-n}$ be its dual. Fix $m > 7$ such that the embedding $\mathcal{S}_{-7} \hookrightarrow \mathcal{S}_{-m}$ is Hilbert–Schmidt, $w > 9$ such that $\mathcal{S}_{-m-2} \hookrightarrow \mathcal{S}_{-w}$ is Hilbert–Schmidt, and $r > 11$ such that $\mathcal{S}_{-w-2} \hookrightarrow \mathcal{S}_{-r}$ is Hilbert–Schmidt, and define the signed distribution-valued fluctuation process

$$
Z^N_t := a(N)\sqrt{N}\bigl(\mu^{\delta, N}_t - \bar{\mu}_t\bigr), \qquad t \in [0, T],
$$

taking values in $C([0, T], \mathcal{S}_{-r})$. For $\nu \in \mathcal{P}_2(\mathbb{R})$ and $\varphi \in C^\infty_c(\mathbb{R})$ let

$$
\bar{L}_\nu \varphi(x) = \bar{\gamma}(x, \nu)\varphi'(x) + \bar{D}(x, \nu)\varphi''(x) + \int_{\mathbb{R}} \Bigl[\frac{\delta \bar{\gamma}}{\delta m}(z, \nu)[x]\,\varphi'(z) + \frac{\delta \bar{D}}{\delta m}(z, \nu)[x]\,\varphi''(z)\Bigr]\,\nu(dz),
$$

where $\frac{\delta}{\delta m}$ is the linear functional derivative. For $Z \in C([0, T], \mathcal{S}_{-r})$, let $\mathcal{P}^*(Z)$ be the set of measures $Q$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}^2 \times [0, T]$ such that (i) for all $t \in [0, T]$ and $\varphi \in C^\infty_c(\mathbb{R})$,

$$
\langle Z_t, \varphi \rangle = \int_0^t \langle Z_s, \bar{L}_{\bar{\mu}_s} \varphi \rangle\, ds + \int_{\mathbb{R} \times \mathbb{R} \times \mathbb{R}^2 \times [0, t]} \Bigl(\sigma z_1 + \bigl[\tau_1 z_1 + \tau_2 z_2\bigr]\, \partial_y \Phi\Bigr)(x, y, \bar{\mu}_s)\, \varphi'(x)\, Q(dx\,dy\,dz\,ds),
$$

(ii) $\int (z_1^2 + z_2^2)\, Q(dx\,dy\,dz\,ds) < \infty$, and (iii) $Q(dx\,dy\,dz\,ds) = \kappa(dz; x, y, s)\, \pi(dy; x, \bar{\mu}_s)\, \bar{\mu}_s(dx)\, ds$ for a stochastic kernel $\kappa$.

**Theorem (Bezemek–Spiliopoulos multiscale MDP).** Assume (A1)–(A12) and (A′13) of Bezemek–Spiliopoulos (Sections 2–3): uniform ellipticity of the fast noise, $0 < \lambda_- \le \tau_1^2 + \tau_2^2 \le \lambda_+$, with $\tau_1, \tau_2$ having two bounded $y$-derivatives (A1); near-Ornstein–Uhlenbeck dissipativity of the fast drift (A2); centering, $\int_{\mathbb{R}} b(x, y, \mu)\, \pi(dy; x, \mu) = 0$ (A3); strong well-posedness of the particle system, of the slow–fast McKean–Vlasov system, and of the equation for $\bar{X}$ (A4); boundedness of $g$ and $\sigma$, linear growth of $b$ and $c$ in $y$, and joint continuity (A5); existence, regularity, and growth of the solutions of the Poisson equations, the doubled corrector included (A6)–(A8), (A11); Lipschitz continuity (A9); and regularity in the measure argument of the coefficients and of $\bar{\gamma}$, $\bar{D}$ (A10), (A12), (A′13). Then $(Z^N)_{N \ge 1}$ satisfies the large deviation principle in $C([0, T], \mathcal{S}_{-r})$ at speed $a(N)^{-2}$ with good rate function

$$
I_{\mathrm{MDP}}(Z) = \inf_{Q \in \mathcal{P}^*(Z)} \frac{1}{2} \int_{\mathbb{R} \times \mathbb{R} \times \mathbb{R}^2 \times [0, T]} (z_1^2 + z_2^2)\, Q(dx\,dy\,dz\,dt),
$$

with $\inf \emptyset = +\infty$ and $I_{\mathrm{MDP}}(Z) := +\infty$ for $Z \in C([0, T], \mathcal{S}_{-r}) \setminus C([0, T], \mathcal{S}_{-w})$ (Theorem 3.2). If in addition $\bar{D}(x, \mu) > 0$ for all $x \in \mathbb{R}$ and $\mu \in \mathcal{P}_2(\mathbb{R})$, then

$$
I_{\mathrm{MDP}}(Z) = \frac{1}{4} \int_0^T \sup_{\varphi} \frac{\langle \dot{Z}_t - \bar{L}^*_{\bar{\mu}_t} Z_t, \varphi \rangle^2}{\mathbb{E}\bigl[\bar{D}(\bar{X}_t, \bar{\mu}_t)\, |\varphi'(\bar{X}_t)|^2\bigr]}\, dt,
$$

the supremum over $\varphi \in C^\infty_c(\mathbb{R})$ with $\mathbb{E}[\bar{D}(\bar{X}_t, \bar{\mu}_t)|\varphi'(\bar{X}_t)|^2] \ne 0$, when $Z_0 = 0$, $Z$ is absolutely continuous in the sense of Dawson–Gärtner (Definition 4.1 of the source), and $Z \in C([0, T], \mathcal{S}_{-w})$, and $I_{\mathrm{MDP}}(Z) = +\infty$ otherwise; here $\dot{Z}$ is the time derivative of $Z$ in the sense of distributions and $\bar{L}^*_\nu : \mathcal{S}_{-w} \to \mathcal{S}_{-(w+2)}$ is the adjoint of $\bar{L}_\nu$ (Proposition 4.3, Equation (39)). The factor is $\frac{1}{4}$, not $\frac{1}{2}$, because $2\bar{D}$, not $\bar{D}$, is the squared diffusion coefficient of $\bar{X}$.

## Depends on

- [Large deviation principle for weakly interacting multiscale particle systems](multiscale-ldp-for-weakly-interacting-particle-systems.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)
- [Weighted dual Sobolev spaces on the real line](weighted-dual-sobolev-spaces.md)
- [The doubled-corrector Poisson problem](doubled-corrector-poisson-problem.md)
- [Dawson–Gärtner absolute continuity of distribution paths](dawson-gartner-path-absolute-continuity.md)

## Proof depends on

- [Large deviation principle for weakly interacting multiscale particle systems](multiscale-ldp-for-weakly-interacting-particle-systems.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)
- [Bryc–Varadhan equivalence of Laplace principle and large deviation principle](../freidlin-wentzell-small-noise-ldp/laplace-principle-equivalence-with-large-deviations.md)
- [Auxiliary i.i.d. slow–fast McKean–Vlasov system](auxiliary-iid-slow-fast-system.md)

## Expansion

1. **Weighted dual Sobolev topology.** The weighted spaces are defined in the linked page. Establish the existence of indices for which the canonical embeddings $\mathcal S_{-7}\hookrightarrow\mathcal S_{-m}$, $\mathcal S_{-(m+2)}\hookrightarrow\mathcal S_{-w}$, and $\mathcal S_{-(w+2)}\hookrightarrow\mathcal S_{-r}$ are Hilbert–Schmidt (Section 2, equations (5)–(7)). These embeddings support the use of distribution-valued paths in place of the weak topology on signed measures, which is not completely metrizable.
2. **Poisson correctors.** The linked page specifies the doubled equation with its Lions-derivative forcing and product-law normalization. Establish existence and uniqueness in the required solution classes, polynomial growth in the fast variables, and regularity in the slow and measure arguments for the auxiliary Poisson equations and the corrector derivatives used in the estimates (Section 6 and Appendix C).
3. **Controlled coupling and tightness.** The linked page defines the intermediate i.i.d. slow–fast system. Couple each auxiliary copy to the controlled particle of the same index through their common Brownian drivers. Prove the averaging and controlled coupling estimates, and deduce tightness of the controlled fluctuations and occupation measures under the pathwise energy bound (53) below, including tightness of $Z^N$ in $C([0,T],\mathcal S_{-r})$ at zero control (Sections 5 and 7). Account for both scale conditions: Remark 6.2 uses $a(N)\sqrt N\,\delta(N)^\rho\to\lambda\in(0,\infty]$ in the moment estimate and separately needs $a(N)\sqrt N\,\delta(N)\to0$ to eliminate a singular-drift term for general $b$. The first condition does not imply the second when $\lambda=+\infty$.
4. **Laplace bounds and negative-Sobolev equivalence.** Identify the controlled limit and establish both Laplace bounds and compactness of the rate sublevels (Sections 8–10); then apply the linked Laplace-to-large-deviation equivalence for Theorems 3.1–3.2. The linked Dawson–Gärtner definition specifies the path regularity condition only. Establish the distributional time derivative and the adjoint bounds, the space-time dual formula of Lemma 4.5, and its equivalence to the pointwise-in-time formula of Proposition 4.3, including the infinite-value cases. Equation (39) has prefactor $1/4$ when its denominator uses $\bar D$; a prefactor of $1/2$ requires the denominator to use $2\bar D$.

- Prove that a Laplace principle with speed $a(N)^{-2}$ and a good rate function implies the large deviation principle with the same speed and rate function (used without proof in Bezemek and Spiliopoulos, 2024, §5, p. 1297, citing Dupuis and Ellis, 1997).
- For progressively measurable controls $\tilde u_i^N=(\tilde u_i^{N,1},\tilde u_i^{N,2})$, set $E_N=N^{-1}\sum_i\int_0^T |\tilde u_i^N(s)|^2\,ds$. In the particle equations replace $(dW^i,dB^i)$ by $(dW^i,dB^i)+\tilde u_i^N(t)\,dt/(a(N)\sqrt N)$, also using the controlled states and empirical measure in the coefficients. Denote these states by $(\tilde X^i,\tilde Y^i)$ and put $\tilde\mu^N_t=N^{-1}\sum_i\delta_{\tilde X^i_t}$. The controlled pair in (54)–(56) consists of
  $\tilde Z^N_t=a(N)\sqrt N(\tilde\mu^N_t-\bar\mu_t),\qquad Q^N(dx\,dy\,dz\,dt)=\frac1N\sum_i\delta_{(\tilde X^i_t,\tilde Y^i_t,\tilde u_i^N(t))}(dx\,dy\,dz)\,dt$.
- For bounded continuous $F$ on $C([0,T];\mathcal S_{-\tau})$, $\tau\ge w$, establish $-a(N)^2\log\mathbb E\exp(-F(Z^N)/a(N)^2)=\inf\mathbb E[E_N/2+F(\tilde Z^N)]$ over the control class with $\sup_N\mathbb E E_N<\infty$ (Bezemek and Spiliopoulos, §5, (51)–(52)).
- For tightness and limit identification impose the stronger bound (53): for a deterministic $K<\infty$, $E_N\le K$ almost surely for every $N$. Under this bound and the scaling condition above, with finite $\lambda$, prove tightness of $\tilde Z^N$ in $C([0,T];\mathcal S_{-m})$ with the uniform topology (Proposition 7.8) and of $Q^N$ in the space $\mathcal M$ of finite measures on $\mathbb R^2\times\mathbb R^2\times[0,T]$ with time marginal $dt$, with the weak topology (Proposition 7.10, pp. 1330–1331).
- Prove that for every $p \ge 1$ the auxiliary i.i.d. slow–fast McKean–Vlasov particles $\bar X^\epsilon$ satisfy $\sup_{\epsilon > 0} \sup_{t \in [0, T]} \mathbb E|\bar X^\epsilon_t|^p \le C(T, p)[1 + |\eta^x|^p + |\eta^y|^p]$ (stated without proof in Bezemek and Spiliopoulos, 2024, Lemma 8.1, p. 1332, with the coefficient $1$ for $|\eta^x|^p$).
- Under (53), take any subsequence along which $(\tilde Z^N,Q^N)\Rightarrow(Z,Q)$ jointly in distribution in $C([0,T];\mathcal S_{-m})\times\mathcal M$ with the product topology (p. 1331). Prove that the limit satisfies the controlled equation (32) almost surely (Proposition 8.3, pp. 1333–1334).
- For every such subsequential limit prove also that $Q\in\mathcal P^*(Z)$ almost surely, including the energy and disintegration requirements (Proposition 8.4, pp. 1334–1337).
- Prove that if $Q \in \mathcal P^*(Z)$ and $Q \in \mathcal P^*(\tilde Z)$ then $Z = \tilde Z$ in $C([0, T]; \mathcal S_{-r})$ (Bezemek and Spiliopoulos, 2024, Proposition 8.8 and its proof, pp. 1339–1340).
- Prove the Laplace principle lower bound (30) (Bezemek and Spiliopoulos, 2024, Proposition 9.1 and its proof, pp. 1340–1341).
- Prove the Laplace principle upper bound (31) (Bezemek and Spiliopoulos, 2024, Proposition 10.1 and its proof, pp. 1341–1347).

## Sources

- Z. W. Bezemek and K. Spiliopoulos, *Moderate deviations for fully coupled multiscale weakly interacting particle systems*, Stoch. Partial Differ. Equ. Anal. Comput. 12 (2024), 1265–1373, Section 1, Theorem 3.1, Theorem 3.2, and Section 4 (Proposition 4.3), [Springer](https://doi.org/10.1007/s40072-023-00301-0), [NSF PAR](https://par.nsf.gov/servlets/purl/10621349).
