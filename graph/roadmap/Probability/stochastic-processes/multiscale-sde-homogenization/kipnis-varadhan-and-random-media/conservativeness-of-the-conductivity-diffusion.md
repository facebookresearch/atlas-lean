# Conservativeness of the conductivity diffusion

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$.

For almost every $\omega$ the process has infinite lifetime under $P_x^\omega$ for every $x\in\mathbb R^d$. Equivalently, its transition semigroup preserves the constant one.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [Dirichlet form](../../../../Probability/markov-chains/dirichlet-forms/is-dirichlet-form.md)

## Proof depends on

- [Translation of the conductivity heat kernels](translation-of-conductivity-kernels.md)
- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Expansion

First work with the same energy on the reference measure $\Lambda(\tau_x\omega)\,dx$. Prove infinite lifetime there by cutoff estimates and volume growth, then stationarity and ergodicity of its environment process using its own kernels and the law $\Lambda\,d\mathbb P/\mathbb E\Lambda$. Establish divergence of the clock integrating $1/\Lambda$ before transferring infinite lifetime to the $dx$ process. Extend the result to every starting point using transition densities. Do not use ergodicity of the $dx$ process for these steps.

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §3.1, p. 1550, and §3.2, Theorem 3.1, p. 1552.
