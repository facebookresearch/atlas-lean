# Scaling limit of the discrete GFF on graphs whose random walks converge to Brownian motion

Consider weighted graphs in a bounded planar domain whose killed random-walk expectations, at times sped up by $\delta^{-2}$, converge on test functions to those of speed-two Brownian motion killed on leaving the domain. Assume also that the rescaled exit times are uniformly integrable and that the rescaled vertex counts converge against continuous compactly supported functions. Then the zero-boundary discrete GFFs, tested against smooth compactly supported functions with weight $\delta^2$, converge in finite-dimensional distributions to the continuum zero-boundary GFF divided by $\sqrt{2\pi}$.

Let $D \subset \mathbb{R}^2$ be a bounded domain, open and connected, whose boundary points are all regular: $P_b(\tau = 0) = 1$ for every $b \in \partial D$. Here $B$ is a Brownian motion on $\mathbb{R}^2$ with speed two, that is $B_t = (W^1_{2t}, W^2_{2t})$ for independent standard Brownian motions $W^1, W^2$, so that its generator is $\Delta$. $P_x$ and $E_x$ are its law and expectation when started at $x$, and $\tau := \inf\{t > 0 : B_t \notin D\}$.

For each $\delta > 0$ let $G_\delta$ be a finite connected simple graph whose vertex set $v(G_\delta)$ lies in $D$, with edge weights $w_{xy} = w_{yx} > 0$ and a nonempty set of boundary vertices $\partial_\delta \subsetneq v(G_\delta)$. Let $P^\delta_x$ and $E^\delta_x$ be the law and expectation of the continuous-time random walk $X$ on $G_\delta$ started at $x$, which jumps from $x$ to $y$ at rate $w_{xy}$ on edges and at rate zero off the edges for $x\ne y$. The diagonal entries of the rate matrix are minus the total rates out of each vertex. Let $\tau_\delta$ be its first hitting time of $\partial_\delta$, including time zero. Write $1_A$ for the indicator of the event $A$. Assume:

1. For every $\phi\in C_c^\infty(D)$, extended by zero outside $D$, and every $T>0$, as $\delta\to0$, uniformly over $s\in[0,T]$ and $x\in v(G_\delta)$,

    $$
    E^\delta_x\bigl[\phi(X_{s\delta^{-2}})\, 1_{\{\tau_\delta > s\delta^{-2}\}}\bigr] - E_x\bigl[\phi(B_s)\, 1_{\{\tau > s\}}\bigr] \to 0.
    $$

2. The rescaled times $\delta^2 \tau_\delta$ are uniformly integrable: for every $\varepsilon > 0$ there is $K < \infty$ such that $E^\delta_x[\delta^2 \tau_\delta\, 1_{\{\tau_\delta \ge K\delta^{-2}\}}] \le \varepsilon$ for all $\delta > 0$ and all $x \in v(G_\delta)$.
3. For every real continuous compactly supported function $u$ on $D$,

    $$
    \delta^2 \sum_{x \in v(G_\delta)} u(x) \longrightarrow \int_D u(x)\,dx \qquad (\delta\to0),
    $$

    where $dx$ is planar Lebesgue measure. This is convergence of the rescaled vertex counting measures against continuous tests of compact support in $D$.

Let $h_\delta$ be the zero-boundary discrete Gaussian free field on $G_\delta$ with conductances $w$ and boundary $\partial_\delta$. For $\phi \in C_c^\infty(D)$ put $h_\delta(\phi) := \delta^2 \sum_{x \in v(G_\delta)} h_\delta(x)\, \phi(x)$. Then for every $k \ge 1$ and all $\phi_1, \dots, \phi_k \in C_c^\infty(D)$,

$$
\bigl(h_\delta(\phi_i)\bigr)_{i=1}^k \xrightarrow{\ d\ } \bigl((2\pi)^{-1/2} (h, \phi_i)\bigr)_{i=1}^k \qquad (\delta \to 0),
$$

where $h$ is the continuum zero-boundary Gaussian free field on $D$, and convergence in distribution means weak convergence of the laws on $\mathbb R^k$.

This page uses connected graphs with at least one vertex outside $\partial_\delta$, the setting of the linked discrete Gaussian free field. Berestycki–Powell's Theorem 1.64 does not require those two graph restrictions. Condition 3 gives the vertex-density input in the form used in the final summation on pp. 57–58 of the proof, rather than the open-set quantifier printed in (1.52) of arXiv:2404.16642v2.

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)
- [Continuum zero-boundary Gaussian free field](continuum-gaussian-free-field.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Path of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Hitting time of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Smooth compactly supported test functions](../../../Analysis/partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/smooth-test-space.md)
- [Uniform integrability](../../martingales/uniform-integrability/uniform-integrability.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Weak topology of probability measures](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-space-are-metrizable.md)

## Proof depends on

- [Green-function covariance of the discrete GFF](dgff-green-function-covariance.md)
- [Continuum zero-boundary Gaussian free field](continuum-gaussian-free-field.md)
- [Planar Dirichlet inner product and Green’s function](continuum-dirichlet-inner-product-and-green-function.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Cramér–Wold device](../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)
- [Characteristic function of a Gaussian law](../../distributions/continuous/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Lévy’s continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Expansion

Record the continuum facts the source's proof uses (pp. 56–58):

- **Occupation times.** The Green function of speed-two Brownian motion killed on leaving $D$ is $G^D_0(x, y) = \int_0^\infty p^D_t(x, y)\, dt$ for distinct $x,y\in D$, where $p^D_t$ is the transition density of the killed motion. It satisfies $E_x \int_0^{\tau} \phi(B_s)\, ds = \int_D G^D_0(x, y)\, \phi(y)\, dy$ (Definition 1.11 and (1.12)–(1.14), pp. 20–21). It equals $G_D / (2\pi)$ for the Green function $G_D$ of [Planar Dirichlet inner product and Green's function](continuum-dirichlet-inner-product-and-green-function.md) (Remark 1.12, p. 21).
- **Uniform tail bound.** The proof truncates the Brownian occupation integral using $\lim_{K\to\infty}\sup_{x\in D}\int_K^\infty P_x(\tau>t)\,dt=0$ on bounded $D$ (p. 57). Record this bound separately from the finiteness of $\sup_{x\in D}E_x\tau$.
- **Continuity and vertex summation.** Record continuity in $x$ of the right-hand side of (1.54), the uniform convergence in (1.54) over vertices, and the subsequent counting-measure integration against the continuous compactly supported product with $\phi$ (pp. 57–58).

## Remarks

The source's claims beyond the statement above. "When the area of each face $f$ surrounding a given $x \in v(G_\delta)$ is constant as a function of $x$ (and of order $\delta^2$) then the quantity $h_\delta(\phi) = \delta^2 \sum_{x \in v(G_\delta)} h(x)\phi(x)$ may be viewed up to a multiple factor (coming from the area of each cell) as the integral of $h_\delta$ against the test function $\phi$, provided that we extend $h_\delta$ to all of $\mathbb{R}^2$ by setting it equal to $h(x)$ in the face $f$. In that case Theorem 1.64 says that $h_\delta$, thus extended and viewed as a stochastic process indexed by $\mathcal{D}_0(D)$, converges in the sense of finite dimensional distributions to a (multiple of) the continuum Gaussian free field." (Remark 1.65(1), p. 58).

For the square lattice on admissible lattice approximations, see [Scaling limit of the square-lattice DGFF on admissible lattice approximations](square-lattice-dgff-scaling-limit.md).

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering and pages as in arXiv:2404.16642v2:
  - Section 1.1, Definitions 1.1 and 1.5 and Theorem 1.8, pp. 12–17;
  - Section 1.2, the speed-two convention, p. 19, regular boundary points, p. 22, and Definition 1.11 and Remark 1.12, p. 21, for the normalization;
  - Section 1.3, the regular-domain convention, p. 29, and Remark 1.32, (1.30), p. 33;
  - Section 1.14, assumptions (1.50)–(1.51) and Theorem 1.64, p. 56; the occupation integral (1.54) and the final continuous-test vertex summation, pp. 57–58, for the vertex-density formulation used here.
