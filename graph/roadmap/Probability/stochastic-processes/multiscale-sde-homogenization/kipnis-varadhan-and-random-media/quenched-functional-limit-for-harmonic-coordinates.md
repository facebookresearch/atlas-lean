# Quenched functional limit for harmonic coordinates

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$. Write $c_i^{\mathrm{rad}}$ for the radial primitive of the potential projection $U^i$ of the coordinate vector $e_i$. Use the continuous representative $y_i$ of the weakly harmonic class $x_i-c_i^{\mathrm{rad}}(x,\omega)$, anchored by $y_i(0,\omega)=0$. Set $y=(y_i)_{i=1}^d$ and $c(x,\omega)=x-y(x,\omega)$ everywhere. Set $M_t^\varepsilon=\varepsilon y(X_{t/\varepsilon^2},\omega)$ and $D_{ij}=2\mathbb E[(e_i-U^i)^\top a(e_j-U^j)]$.

For almost every $\omega$, the laws of $M^\varepsilon$ under $P_0^\omega$ converge weakly as $\varepsilon\downarrow0$ in $C([0,\infty),\mathbb R^d)$, with uniform convergence on compact time intervals, to the law of $D^{1/2}B$. Here $B$ is standard $d$-dimensional Brownian motion and $D^{1/2}$ is the positive square root.

## Depends on

- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)
- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)
- [The covariance matrix from the potential projections](effective-covariance-from-potential-projections.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [Quenched limit of the rescaled coordinate brackets](quenched-limit-of-the-coordinate-brackets.md)
- [Functional limit theorem for vector local martingales](multivariate-martingale-functional-limit.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §5, proof of Theorem 1.1(ii), p. 1560, martingale limit before (5.4).
