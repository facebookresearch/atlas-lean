# Quenched Brownian limit of stationary conductivity diffusions

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$.

Let $U^i$ be the energy projection of the coordinate vector $e_i$ onto the potential fields and set

$$
D_{ij}=2\mathbb E[(e_i-U^i)^\top a(e_j-U^j)]\qquad(1\le i,j\le d).
$$

For almost every $\omega$, under $P_0^\omega$ the processes $(\varepsilon X_{t/\varepsilon^2})_{t\ge0}$ converge in distribution as $\varepsilon\downarrow0$ to $D^{1/2}B$ on $C([0,\infty),\mathbb R^d)$ with uniform convergence on compact intervals. Here $B$ is standard $d$-dimensional Brownian motion and $D$ is deterministic and positive definite. The same matrix satisfies

$$
\lim_{t\to\infty}t^{-1}E_0^\omega[X_t^i X_t^j]=D_{ij}
$$

for almost every $\omega$, where $E_0^\omega$ denotes expectation under the fixed-environment law.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)
- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [The covariance matrix from the potential projections](effective-covariance-from-potential-projections.md)
- [Quenched functional limit for harmonic coordinates](quenched-functional-limit-for-harmonic-coordinates.md)
- [Uniform negligibility of the corrector along the diffusion](negligibility-of-the-diffusion-corrector.md)
- [Converging together in a pseudo-emetric space](../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)

## Expansion

Separate convergence of the second moments in part (i) from the path limit in part (ii). For the latter, transfer the harmonic-coordinate limit along the vanishing corrector on each compact time interval. Weak convergence alone does not supply part (i).

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §1, Theorem 1.1(i)–(ii), p. 1537; §4.1, Proposition 4.1, p. 1554; §5, pp. 1560–1561.

## Related topics

- [Annealed invariance principle for diffusions in stationary random media](annealed-homogenization-in-stationary-random-media.md)
- [Generalized gradient corrector in stationary ergodic random media](abstract-corrector-equation-in-random-media.md)
