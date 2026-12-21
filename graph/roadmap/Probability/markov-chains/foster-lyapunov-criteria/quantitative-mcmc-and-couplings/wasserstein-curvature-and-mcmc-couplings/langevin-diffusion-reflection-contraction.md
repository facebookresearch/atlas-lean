# Wasserstein contraction for reflected Langevin diffusions

Let $d\ge 1$, let $U\in C^2(\mathbb R^d,\mathbb R)$ have $L$-Lipschitz gradient ($L>0$), and suppose there are a continuous $\kappa:(0,\infty)\to\mathbb R$, $R_0\ge 0$ and $m>0$ such that, for $x\ne y$ and $r=\|x-y\|_2$,

$$
\langle \nabla U(x)-\nabla U(y),x-y\rangle\ge \kappa(r)r^2,
\qquad \kappa(r)\ge m\quad(r>R_0).
$$

Let $(P_t)_{t\ge 0}$ be the transition semigroup of $dX_t=-\nabla U(X_t)\,dt+\sqrt{2}\,dB_t$, with $B$ a $d$-dimensional Brownian motion. Put $k(r)=\max(\kappa(r),-L)$, $k^-(r)=\max(-k(r),0)$, and choose $R_1=R_0+\sqrt{8/m}$. Define

$$
\varphi(r)=\exp\!\left(-\frac14\int_0^r s k^-(s)\,ds\right),
\qquad \Phi(r)=\int_0^r \varphi(s)\,ds,
\qquad I=\int_0^{R_1}\frac{\Phi(s)}{\varphi(s)}\,ds,
$$

$$
g(r)=1-\frac{1}{2I}\int_0^{r\wedge R_1}\frac{\Phi(s)}{\varphi(s)}\,ds,
\qquad f(r)=\int_0^r \varphi(s)g(s)\,ds,
\qquad c=\frac{2}{I}.
$$

Then $f$ is increasing and concave, with $f(0)=0$ and $\varphi(R_0)r/2\le f(r)\le r$ for $r\ge 0$. The rate $c>0$ uses only the displayed scalar inputs and has no explicit dependence on $d$. Let $W_f$ denote the $L^1$-Wasserstein distance for $d_f(x,y)=f(\|x-y\|_2)$. For Borel probability measures $\mu,\nu$ with finite first moments and every $t\ge 0$, reflection coupling yields

$$
W_f(\mu P_t,\nu P_t)\le e^{-ct}W_f(\mu,\nu).
$$

The [unadjusted Euler-chain result](langevin-euler-reflection-contraction.md) uses a different coupling and distance function.

## Depends on

- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Radial distance of reflection-coupled Langevin diffusions](langevin-reflection-radial-distance.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Expansion

- Add pages, each with its source, for the inputs of the statement and proof that no page states: strong existence and pathwise uniqueness of the Langevin SDE on $\mathbb R^d$ with Lipschitz drift and constant nondegenerate diffusion coefficient, with its Markov transition semigroup; and the existence of the reflection coupling as a diffusion on $\mathbb R^{2d}$ whose second marginal solves the same SDE, by Lévy's characterization, together with uniqueness in law of that SDE, so that the coupled pair couples $\mu P_t$ and $\nu P_t$.

## Sources

- A. Eberle, *Reflection couplings and contraction rates for diffusions*, Probability Theory and Related Fields 166 (2016), 851–886, (6)–(13), Theorem 1, Corollary 2, and §4, [DOI:10.1007/s00440-015-0673-1](https://doi.org/10.1007/s00440-015-0673-1). This is the Euclidean, noise-$\sqrt{2}I_d$ case of the construction, using a lower curvature profile and radii satisfying the bounds in the proof.
