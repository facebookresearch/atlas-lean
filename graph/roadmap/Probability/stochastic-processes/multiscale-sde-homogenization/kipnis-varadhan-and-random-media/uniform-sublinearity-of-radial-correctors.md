# Uniform sublinearity on expanding balls

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Write $c=(c_1,\ldots,c_d)$ for the radial primitives of the potential projections of the coordinate vectors and set $c^\varepsilon(x)=\varepsilon c(x/\varepsilon,\omega)$.

For each $R>0$, for almost every $\omega$,

$$
\lim_{\varepsilon\downarrow0}\operatorname*{ess\,sup}_{|x|\le R}|c^\varepsilon(x)|=0.
$$

Here $|\cdot|$ is the Euclidean norm and the essential supremum is with respect to Lebesgue measure. No pointwise version of the radial integral is selected by this estimate.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [The corrector as a radial primitive](radial-primitive-of-the-corrector.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Averaged decay of the rescaled correctors](averaged-decay-of-rescaled-correctors.md)
- [Moser estimate for the inhomogeneous conductivity equation](moser-estimate-for-the-corrector-equation.md)
- [Weak harmonicity of corrected coordinates](weak-harmonic-coordinates.md)

## Expansion

Separate the rescaled weak equation from the bound on the spatial averages of $\lambda^{-q}$ and $\Lambda^p$ for finite exponents. In dimensions at least two use (2.14) on a larger ball with exponent $2p^*$. Keep the one-dimensional case separate from the Sobolev iteration.

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §5, Proposition 5.1, (5.3) and its proof, p. 1560.
