# Quenched limit of the rescaled coordinate brackets

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$. Set $y(x,\omega)=x-c(x,\omega)$, where $c$ is the vector of radial primitives of the potential projections $U^i$ of the coordinate vectors $e_i$. Set $M_t^\varepsilon=\varepsilon y(X_{t/\varepsilon^2},\omega)$ and $D_{ij}=2\mathbb E[(e_i-U^i)^\top a(e_j-U^j)]$.

For almost every $\omega$, each $t>0$ and $1\le i,j\le d$,

$$
\lim_{\varepsilon\downarrow0}\langle M^{\varepsilon,i},M^{\varepsilon,j}\rangle_t=tD_{ij}
$$

almost surely and in $L^1$ under $P_0^\omega$.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)
- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [The covariance matrix from the potential projections](effective-covariance-from-potential-projections.md)
- [Quadratic variation of continuous local martingales](../../../../Probability/martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Proof depends on

- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [Ergodicity of the medium along the conductivity diffusion](ergodicity-for-the-conductivity-diffusion.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §5, proof of Theorem 1.1(ii), p. 1560, bracket limit following the martingale decomposition.
