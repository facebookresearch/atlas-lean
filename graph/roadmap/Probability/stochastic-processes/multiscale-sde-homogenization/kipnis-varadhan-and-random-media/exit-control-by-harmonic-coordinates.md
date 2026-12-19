# Exit control by the stopped harmonic coordinates

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$. Write $c_i^{\mathrm{rad}}$ for the radial primitive of the potential projection $U^i$ of the coordinate vector $e_i$. Use the continuous representative $y_i$ of the weakly harmonic class $x_i-c_i^{\mathrm{rad}}(x,\omega)$, anchored by $y_i(0,\omega)=0$. Set $y=(y_i)_{i=1}^d$ and $c(x,\omega)=x-y(x,\omega)$ everywhere.

Put $X_t^\varepsilon=\varepsilon X_{t/\varepsilon^2}$ and $M_t^\varepsilon=\varepsilon y(X_{t/\varepsilon^2},\omega)$. For $T>0$ and $R>1$, for almost every $\omega$ and all sufficiently small $\varepsilon>0$,

$$
P_0^\omega\left(\sup_{0\le t\le T}|X_t^\varepsilon|\ge R\right)
\le P_0^\omega\left(\sup_{0\le t\le T}|M_t^\varepsilon|>R-1\right).
$$

The smallness threshold may depend on the environment and radius.

## Depends on

- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)
- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Uniform sublinearity on expanding balls](uniform-sublinearity-of-radial-correctors.md)
- [Conservativeness of the conductivity diffusion](conservativeness-of-the-conductivity-diffusion.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §5, proof of Theorem 1.1(ii), p. 1561, second term in the estimate for (5.4).
