# Scaling limit of the discrete GFF on graphs whose random walks converge to Brownian motion

Consider weighted graphs in a bounded planar domain whose random walks, sped up by $\delta^{-2}$, converge to speed-two Brownian motion killed on leaving the domain. Assume also that the rescaled exit times are uniformly integrable and that the vertices have asymptotically uniform density. Then the zero-boundary discrete GFFs, tested against smooth compactly supported functions with weight $\delta^2$, converge in finite-dimensional distributions to the continuum zero-boundary GFF divided by $\sqrt{2\pi}$.

Let $D \subset \mathbb{R}^2$ be a bounded domain, open and connected, whose boundary points are all regular: $P_b(\tau = 0) = 1$ for every $b \in \partial D$. Here $B$ is a Brownian motion on $\mathbb{R}^2$ with speed two, that is $B_t = (W^1_{2t}, W^2_{2t})$ for independent standard Brownian motions $W^1, W^2$, so that its generator is $\Delta$. $P_x$ and $E_x$ are its law and expectation when started at $x$, and $\tau := \inf\{t > 0 : B_t \notin D\}$.

For each $\delta > 0$ let $G_\delta$ be a finite connected simple graph whose vertex set $v(G_\delta)$ lies in $D$, with edge weights $w_{xy} = w_{yx} > 0$ and a nonempty set of boundary vertices $\partial_\delta \subsetneq v(G_\delta)$. Let $P^\delta_x$ and $E^\delta_x$ be the law and expectation of the continuous-time random walk $X$ on $G_\delta$ started at $x$, which jumps from $x$ to $y$ at rate $w_{xy}$, and let $\tau_\delta$ be its first hitting time of $\partial_\delta$. Assume:

1. For every $\phi \in C_c^\infty(D)$ and every $T > 0$, as $\delta \to 0$, uniformly over $s \in [0, T]$ and $x \in v(G_\delta)$,

    $$
    E^\delta_x\bigl[\phi(X_{s\delta^{-2}})\, 1_{\{\tau_\delta > s\delta^{-2}\}}\bigr] - E_x\bigl[\phi(B_s)\, 1_{\{\tau > s\}}\bigr] \to 0.
    $$

2. The rescaled times $\delta^2 \tau_\delta$ are uniformly integrable: for every $\varepsilon > 0$ there is $K < \infty$ such that $E^\delta_x[\delta^2 \tau_\delta\, 1_{\{\tau_\delta \ge K\delta^{-2}\}}] \le \varepsilon$ for all $\delta > 0$ and all $x \in v(G_\delta)$.
3. For every open set $A$ with $\overline{A} \subset D$, $\delta^2\, \#\bigl(v(G_\delta) \cap A\bigr) \to \operatorname{Leb}(A)$ as $\delta \to 0$.

Let $h_\delta$ be the zero-boundary discrete Gaussian free field on $G_\delta$ with conductances $w$ and boundary $\partial_\delta$. For $\phi \in C_c^\infty(D)$ put $h_\delta(\phi) := \delta^2 \sum_{x \in v(G_\delta)} h_\delta(x)\, \phi(x)$. Then for every $k \ge 1$ and all $\phi_1, \dots, \phi_k \in C_c^\infty(D)$,

$$
\bigl(h_\delta(\phi_i)\bigr)_{i=1}^k \xrightarrow{\ d\ } \bigl((2\pi)^{-1/2} (h, \phi_i)\bigr)_{i=1}^k \qquad (\delta \to 0),
$$

where $h$ is the continuum zero-boundary Gaussian free field on $D$.

Berestycki–Powell's Theorem 1.64 assumes neither that $G_\delta$ is connected nor that some vertex lies outside $\partial_\delta$. This page states the case where both hold, which is the setting of the linked [discrete Gaussian free field](discrete-gaussian-free-field.md).

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)
- [Continuum zero-boundary Gaussian free field](continuum-gaussian-free-field.md)

## Proof depends on

- [Green-function covariance of the discrete GFF](dgff-green-function-covariance.md)
- [Continuum zero-boundary Gaussian free field](continuum-gaussian-free-field.md)

## Expansion

Record the continuum facts the source's proof uses (pp. 56–58):

- **Occupation times.** The Green function of speed-two Brownian motion killed on leaving $D$ is $G^D_0(x, y) = \int_0^\infty p^D_t(x, y)\, dt$, where $p^D_t$ is the transition density of the killed motion. It satisfies $E_x \int_0^{\tau} \phi(B_s)\, ds = \int_D G^D_0(x, y)\, \phi(y)\, dy$ (Definition 1.11 and (1.12)–(1.14), pp. 20–21). It equals $G_D / (2\pi)$ for the Green function $G_D$ of [Planar Dirichlet inner product and Green's function](continuum-dirichlet-inner-product-and-green-function.md) (Remark 1.12, p. 21).
- **The bound** $\sup_{x \in D} E_x \tau < \infty$ for bounded $D$.
- **Continuity** of $x \mapsto \int_D G^D_0(x, y)\, \phi(y)\, dy$ on $\overline{D}$.

## Remarks

The source's claims beyond the statement above. "When the area of each face $f$ surrounding a given $x \in v(G_\delta)$ is constant as a function of $x$ (and of order $\delta^2$) then the quantity $h_\delta(\phi) = \delta^2 \sum_{x \in v(G_\delta)} h(x)\phi(x)$ may be viewed up to a multiple factor (coming from the area of each cell) as the integral of $h_\delta$ against the test function $\phi$, provided that we extend $h_\delta$ to all of $\mathbb{R}^2$ by setting it equal to $h(x)$ in the face $f$. In that case Theorem 1.64 says that $h_\delta$, thus extended and viewed as a stochastic process indexed by $\mathcal{D}_0(D)$, converges in the sense of finite dimensional distributions to a (multiple of) the continuum Gaussian free field. This applies in particular to any periodic lattice such as the square, triangular or hexagonal lattices." (Remark 1.65(1), p. 58).

For the square lattice on admissible lattice approximations, see [Scaling limit of the square-lattice DGFF on admissible lattice approximations](square-lattice-dgff-scaling-limit.md).

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering and pages as in arXiv:2404.16642v2:
  - Section 1.1, Definitions 1.1 and 1.5 and Theorem 1.8, pp. 12–17;
  - Section 1.2, the speed-two convention, p. 19, regular boundary points, p. 22, and Definition 1.11 and Remark 1.12, p. 21, for the normalization;
  - Section 1.3, the regular-domain convention, p. 29, and Remark 1.32, (1.30), p. 33;
  - Section 1.14, the assumptions (1.50)–(1.52) and Theorem 1.64, p. 56, with the proof, pp. 56–58.
