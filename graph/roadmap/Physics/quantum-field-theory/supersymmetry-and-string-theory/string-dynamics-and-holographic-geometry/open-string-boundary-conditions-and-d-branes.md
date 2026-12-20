# Open-string boundary conditions, D-branes and T-duality

Varying the open-string Polyakov action with free endpoints leaves a boundary term that vanishes, coordinate by coordinate, under Neumann or Dirichlet conditions; Dirichlet directions confine the endpoints to a hyperplane, a D-brane. On a circle of radius $R$, T-duality exchanges the two conditions and the radii $R$ and $\alpha'/R$.

**Setting.** Let $D\ge2$, $\eta=\mathrm{diag}(-1,1,\dots,1)$ on $\mathbb{R}^D$, $X_\mu=\eta_{\mu\nu}X^\nu$, and $T>0$. The open-string worldsheet is $\Sigma=\mathbb{R}\times[0,\pi]$ with coordinates $(\sigma^0,\sigma^1)=(\tau,\sigma)$. Let $h$ be a Lorentzian metric and $X:\Sigma\to\mathbb{R}^D$ a map, both smooth up to the boundary, with the [Polyakov action](nambu-goto-and-polyakov-string-actions.md)

$$
S_{\mathrm{P}}[X,h]=-\frac T2\int_\Sigma\sqrt{-\det h}\;h^{ab}\,\partial_aX^\mu\partial_bX_\mu\;d\tau\,d\sigma
$$

over regions $[\tau_1,\tau_2]\times[0,\pi]$. Variations $\delta X$, $\delta h$ are smooth up to the boundary with support in such a region, and $\delta X$ need not vanish at $\sigma=0,\pi$.

**Theorem.**

1. **First variation.** For such variations,

    $$
    \delta S_{\mathrm{P}}=T\int_\Sigma\partial_a\big(\sqrt{-\det h}\,h^{ab}\partial_bX_\mu\big)\,\delta X^\mu\,d\tau\,d\sigma-T\int_{\mathbb{R}}\Big[\sqrt{-\det h}\,h^{\sigma b}\partial_bX_\mu\,\delta X^\mu\Big]_{\sigma=0}^{\sigma=\pi}d\tau-\frac T2\int_\Sigma\sqrt{-\det h}\;T_{ab}\,\delta h^{ab}\,d\tau\,d\sigma ,
    $$

    with $T_{ab}$ the worldsheet stress tensor of the Polyakov action.
2. **Boundary conditions.** Fix, for each endpoint $s\in\{0,\pi\}$, a set $\mathcal{D}_s\subseteq\{0,\dots,D-1\}$ of Dirichlet directions, and admit only configurations with $X^\mu(\tau,s)=x^\mu_s$ constant for $\mu\in\mathcal{D}_s$, hence only variations with $\delta X^\mu(\tau,s)=0$ for $\mu\in\mathcal{D}_s$ and arbitrary $\delta X^\mu(\tau,s)$ otherwise. Then $(X,h)$ is a critical point if and only if the bulk equations $\partial_a(\sqrt{-\det h}\,h^{ab}\partial_bX^\mu)=0$ and $T_{ab}=0$ hold and every other direction obeys the **Neumann condition** $h^{\sigma b}\partial_bX^\mu=0$ at $\sigma=s$ for $\mu\notin\mathcal{D}_s$. In conformal gauge, $h=e^{2\omega}(-d\tau^2+d\sigma^2)$, the Neumann condition reads $\partial_\sigma X^\mu=0$.
3. **D-branes.** If $\mathcal{D}_s=\{p+1,\dots,D-1\}$ with $0\le p\le D-1$, the endpoint $\sigma=s$ moves in the timelike affine subspace $\{x\in\mathbb{R}^D:x^\mu=x^\mu_s\ \text{for }\mu>p\}$, of dimension $p+1$: a D-brane with $p$ spatial dimensions, space-filling when $p=D-1$. The momentum $P_\mu(\tau)=-T\int_0^\pi\sqrt{-\det h}\,h^{\tau b}\partial_bX_\mu\,d\sigma$ of a critical point is independent of $\tau$ for every $\mu$ outside $\mathcal{D}_0\cup\mathcal{D}_\pi$; Dirichlet directions break translation invariance.
4. **T-duality.** In conformal gauge $h=-d\tau^2+d\sigma^2$, let one coordinate $X=X^{D-1}$ take values in the circle $\mathbb{R}/2\pi R\mathbb{Z}$ and satisfy $\partial_\tau^2X=\partial_\sigma^2X$. There is a smooth real function $\tilde X$, unique up to an additive constant, with

    $$
    \partial_\sigma\tilde X=\partial_\tau X,\qquad \partial_\tau\tilde X=\partial_\sigma X ,
    $$

    and $\tilde X$ solves the same wave equation. At an endpoint, $X$ is Neumann if and only if $\tilde X$ is constant there (Dirichlet), and $X$ is Dirichlet if and only if $\partial_\sigma\tilde X=0$ there (Neumann). If $X$ is Neumann at both ends and its momentum $P=T\int_0^\pi\partial_\tau X\,d\sigma$ equals $n/R$ with $n\in\mathbb{Z}$, the momentum quantization of the quantum theory, then with $T=1/(2\pi\alpha')$

    $$
    \tilde X(\tau,\pi)-\tilde X(\tau,0)=2\pi\alpha'\,\frac nR=2\pi n\tilde R,\qquad \tilde R=\frac{\alpha'}{R},
    $$

    so both endpoints of the dual string sit at one point of the circle of radius $\tilde R$, around which it winds $n$ times.

The closed-string counterpart is the [T-duality of the compactified closed string spectrum](../../t-duality-of-the-compactified-closed-string.md). These are statements about a classical variational problem; D-branes and compact dimensions belong to string models, which are proposed physical frameworks.

## Depends on

- [Nambu–Goto and Polyakov string actions](nambu-goto-and-polyakov-string-actions.md)

## Proof depends on

- [Nambu–Goto and Polyakov string actions](nambu-goto-and-polyakov-string-actions.md)

## Sources

- J. Polchinski, "TASI Lectures on D-Branes", in *Fields, Strings and Duality* (TASI 1996), World Scientific, 1997 ([arXiv:hep-th/9611050v2](https://arxiv.org/abs/hep-th/9611050v2)), §1.1, equations (1)–(3), §2.2, equation (31), and §2.4.
- D. Tong, *Lectures on String Theory*, University of Cambridge Part III lecture notes ([arXiv:0908.0333v3](https://arxiv.org/abs/0908.0333v3)), §3, equations (3.2)–(3.3).
- J. Polchinski, *String Theory, Vol. I: An Introduction to the Bosonic String*, Cambridge University Press, 1998, Chapters 1 and 8 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.17 (not read; unverified).
