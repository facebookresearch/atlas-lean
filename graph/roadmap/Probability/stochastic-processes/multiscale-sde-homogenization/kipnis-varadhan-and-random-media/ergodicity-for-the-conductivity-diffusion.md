# Ergodicity of the medium along the conductivity diffusion

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$.

The process $\eta_t=\tau_{X_t}\omega$ started under $P_0^\omega$ has transition operators

$$
Q_t f(\omega)=E_0^\omega[f(\tau_{X_t}\omega)]
$$

on bounded measurable functions $f$ on the environment space. They define a symmetric strongly continuous semigroup on $L^2(\mathbb P)$, and the environment process is ergodic under the stationary law with initial distribution $\mathbb P$.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [Dirichlet form](../../../../Probability/markov-chains/dirichlet-forms/is-dirichlet-form.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Translation of the conductivity heat kernels](translation-of-conductivity-kernels.md)
- [Conservativeness of the conductivity diffusion](conservativeness-of-the-conductivity-diffusion.md)

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §3.2, definition after Theorem 3.1 and Proposition 3.3, pp. 1552–1553.

## Related topics

- [Stationary ergodic random medium and environment-viewed-from-the-particle process](stationary-ergodic-random-medium-and-environment-process.md)
