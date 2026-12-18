# Uniform negligibility of the corrector along the diffusion

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$.

Write $c_i^{\mathrm{rad}}$ for the radial primitive of the potential projection $U^i$ of the coordinate vector $e_i$. Use the continuous representative $y_i$ of the weakly harmonic class $x_i-c_i^{\mathrm{rad}}(x,\omega)$, anchored by $y_i(0,\omega)=0$. Set $y=(y_i)_{i=1}^d$ and $c(x,\omega)=x-y(x,\omega)$ everywhere. For every $T>0$, $\delta>0$ and almost every $\omega$,

$$
\lim_{\varepsilon\downarrow0}P_0^\omega\left(\sup_{0\le t\le T}\varepsilon|c(X_{t/\varepsilon^2},\omega)|>\delta\right)=0.
$$

## Depends on

- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)
- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)

## Proof depends on

- [Uniform sublinearity on expanding balls](uniform-sublinearity-of-radial-correctors.md)
- [Exit control by the stopped harmonic coordinates](exit-control-by-harmonic-coordinates.md)
- [Quenched functional limit for harmonic coordinates](quenched-functional-limit-for-harmonic-coordinates.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §5, (5.4) and its proof, pp. 1560–1561.
