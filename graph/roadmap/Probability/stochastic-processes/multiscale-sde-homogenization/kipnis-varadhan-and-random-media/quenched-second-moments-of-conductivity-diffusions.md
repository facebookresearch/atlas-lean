# Quenched second moments of stationary conductivity diffusions

Let $a^\omega(x)=a(\tau_x\omega)$ be a stationary ergodic symmetric conductivity on $\mathbb R^d$ with the moment bounds $\Lambda\in L^p$, $\lambda^{-1}\in L^q$, $1/p+1/q<2/d$, where $p,q\in[1,\infty]$. Assume also that $\Lambda(\tau_x\omega)$ and $\lambda(\tau_x\omega)^{-1}$ are locally essentially bounded in $x$ almost surely. Let $P_x^\omega$ be the law started at $x$ of the minimal diffusion $X$ for the form $\mathcal E_{a^\omega}$ on $L^2(\mathbb R^d,dx)$, with no factor $1/2$.

Let $U^i$ be the energy projection of the coordinate vector $e_i$ onto the potential fields and set

$$
D_{ij}=2\mathbb E[(e_i-U^i)^\top a(e_j-U^j)]\qquad(1\le i,j\le d).
$$

For $1\le i,j\le d$, the quenched second moments satisfy

$$
\lim_{t\to\infty}t^{-1}E_0^\omega[X_t^i X_t^j]=D_{ij}
$$

for almost every $\omega$, where $E_0^\omega$ denotes expectation under the fixed-environment law.

## Depends on

- [Stationary symmetric conductivity with moment bounds](conductivity-with-moment-bounds.md)
- [Local energy space of a conductivity](local-conductivity-energy.md)
- [Potential projection in the conductivity inner product](potential-projection-for-conductivities.md)

## Proof depends on

- [The covariance matrix from the potential projections](effective-covariance-from-potential-projections.md)
- [Harmonic coordinate martingale and its bracket](harmonic-coordinate-martingale.md)
- [Quenched limit of the rescaled coordinate brackets](quenched-limit-of-the-coordinate-brackets.md)
- [Uniform sublinearity on expanding balls](uniform-sublinearity-of-radial-correctors.md)
- [Doob's $L^2$ maximal inequality for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)

## Expansion

Use the quenched $L^1$ bracket limit and the martingale isometry for each scalar projection. Pass from the essential bound to a global sublinear bound for the anchored continuous corrector. Absorb the linear error to bound the rescaled second moment of the diffusion. Show that the rescaled corrector tends to zero in $L^2$ before comparing the covariance entries.

## Sources

- A. Chiarini and J.-D. Deuschel, [*Invariance principle for symmetric diffusions in a degenerate and unbounded stationary and ergodic random medium*](https://www.research.unipd.it/bitstream/11577/3420709/2/15-AIHP688.pdf), Ann. Inst. Henri Poincaré Probab. Stat. 52 (2016), §1, Theorem 1.1(i), p. 1537; §4.1, Proposition 4.1, p. 1554.
