# Eyring–Kramers formula for reversible diffusions

Let $X$ solve $dX(t) = -\nabla F(X(t))\,dt + \sqrt{2\varepsilon}\, dW(t)$ on $\mathbb{R}^d$, where $W$ is a standard $d$-dimensional Brownian motion (identity covariance, the noise normalization of this equation) and $F$ satisfies the growth condition (1.3) and the assumptions (H1), (ND) and (IB) of Bovier, Eckhoff, Gayrard and Klein (2004): finitely many local minima, saddle points between minima that are finite sets of isolated points, and non-degenerate Hessians at minima and saddle points. We state the confining case: in addition to these regularity, growth, gate and target hypotheses, assume $F(x) \to +\infty$ as $|x| \to \infty$. The growth bound (1.3) integrates over superlevel sets of $F$ and does not imply this confinement, and the barrier on paths to the target is no substitute for it: without it the diffusion can, with positive probability, escape to infinity without ever reaching the target, and the mean hitting time is then infinite. Let $x_i$ be a local minimum such that the set $M_i$ of the other local minima $y \ne x_i$ with $F(y) \le F(x_i)$ is nonempty, and let the barrier height relative to $M_i$ be

$$F(z^*) - F(x_i), \qquad F(z^*) = \inf_{\omega:\, \omega(0) = x_i,\ \omega(1) \in M_i}\ \sup_{t \in [0, 1]} F(\omega(t)),$$

with the infimum over continuous paths, the height of the saddle between $x_i$ and $M_i$; assume that it is attained at a unique saddle point $z^*$, with non-degenerate Hessian having exactly one negative eigenvalue $\lambda_1^*(z^*)$. The admissible targets are the sets $D = \bigcup_{y \in M_i}\overline{B_\rho(y)}$, closed balls of a fixed radius $\rho > 0$ around the minima in $M_i$, with $\rho$ so small that $D$ is disjoint from the closure of the connected component of $\{F < F(z^*)\}$ that contains $x_i$ and lies at positive distance from $z^*$. Every path from $x_i$ to $D$ then reaches the level $F(z^*)$. Let $\tau_D = \inf\{t \ge 0 : X(t) \in D\}$ be the first hitting time of the closed set $D$ by the continuous process $X$, with $\inf\emptyset = \infty$; since $x_i \notin D$, $\tau_D > 0$ almost surely under $P_{x_i}$. For such $D$, Theorem 3.2 of the source gives the Eyring–Kramers formula (Eq. (3.3))

$$E_{x_i}\tau_D = \frac{2\pi}{|\lambda_1^*(z^*)|}\sqrt{\frac{|\det\nabla^2 F(z^*)|}{\det\nabla^2 F(x_i)}}\; e^{[F(z^*) - F(x_i)]/\varepsilon}\,\bigl(1 + O(\varepsilon^{1/2}|\ln\varepsilon|)\bigr).$$

The proof rests on the sharp capacity estimate of Theorem 3.1 and the representation of mean hitting times through capacities and equilibrium potentials (Section 2).

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md): the first hitting time $\tau_D$ of the closed target $D$, with $\inf\emptyset = \infty$
- [Capacity and equilibrium potential of a reversible diffusion](capacity-equilibrium-potential-reversible-diffusion.md)
- [Saddle points between two sets via minimal paths and gates](saddle-points-minimal-paths-gates.md)

## Proof depends on

- [Representation of mean hitting times by capacities and equilibrium potentials](mean-hitting-time-capacity-equilibrium-potential-representation.md)
- [Sharp asymptotics of capacities for reversible diffusions](sharp-capacity-asymptotics-reversible-diffusion.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Expansion

- Determine the full hypotheses of the following estimates, and prove them under these hypotheses (Bovier, Eckhoff, Gayrard and Klein, 2004, Section 4). For a [closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) $D$ and a point $x\notin D$ let $z^*(x,D)$ be a point at which the infimum over continuous paths from $x$ to $D$ of the maximum of $F$ is attained, and put $H_D=F(z^*(x,D))$, $g=\|\nabla F(z^*(x,D))\|_\infty$ and $K_D=\mathrm{cap}_{B_\rho(x)}(D)$. Let $A$ be a closed set disjoint from $D$ with $x\notin A$, define $H_A$ and $K_A$ in the same way, and let $h_{A,D}$ be the [equilibrium potential](capacity-equilibrium-potential-reversible-diffusion.md).

    - $h_{A,D}(x)\le C\,K_A/K_D$ if $A$ and $D$ have regular complements and $\rho\le c\varepsilon<\mathrm{dist}(x,A\cup D)$, with $C$ depending only on $c$ and $\|\nabla F(x)\|_\infty$ (Proposition 4.3, p. 409).
    - $C_1(g+\sqrt\varepsilon)\,\rho^{d-1}\le e^{H_D/\varepsilon}K_D\le C_2\,\varepsilon\,\rho^{d-2}$ if $\rho g\le c\varepsilon$ (Proposition 4.7 and its proof, pp. 412–413).
    - $h_{A,D}(x)\le C\varepsilon^{-1/2}e^{-(H_A-H_D)/\varepsilon}$ if the saddle points between $A$ and $D$ lie outside $A\cup D$ and $x\ne z^*(x,D)$ (Corollary 4.8, p. 414).

    The two bounds on $K_D$ need more than $\rho g\le c\varepsilon$. Take two balls that satisfy the hypotheses of the [sharp capacity estimate](sharp-capacity-asymptotics-reversible-diffusion.md): let the first be $B_\rho(x)$, centred at a local minimum $x$, let $D$ be the second, and choose for $z^*(x,D)$ one of the saddle points between them. (A lowest path can reach the height $H_D$ at other points too, where the gradient of $F$ need not vanish.) A saddle point is a critical point of $F$, so $g=0$, and the estimate gives $e^{H_D/\varepsilon}K_D$ the order $\varepsilon^{d/2}$ for every sufficiently small radius $\rho\ge\varepsilon$; so the lower bound then needs $\rho$ of order at most $\sqrt\varepsilon$ if $d\ge2$, and the upper bound needs $\rho$ of order at least $\sqrt\varepsilon$ if $d\ge3$.
- Number the local minima of $F$ as $x_1,\dots,x_n$ in any order. Fix $\rho_0>0$, independent of $\varepsilon$, so small that the closed balls of radius $\rho_0$ around $x_1,\dots,x_n$ lie in pairwise disjoint convex open sets, on each of which $F$ is strictly convex; each of these balls then contains no critical point of $F$ except its centre. Let $S_k$ be the union of the closed balls of a common radius $\rho$ around $x_1,\dots,x_k$, where $\varepsilon\le\rho\le\rho_0$, and let $j>k$. Assume that $F(z^*(x_i,x_j))<F(z^*(x_i,S_k))$ for every $i>k$ with $i\ne j$; this is condition (6.7) in Theorem 6.2 of Bovier, Eckhoff, Gayrard and Klein (2004, Section 6, p. 420). Prove that in this case the mean hitting time of $S_k$, started from $x_j$, equals a sum of local Laplace masses $(2\pi\varepsilon)^{d/2}e^{-F(x_i)/\varepsilon}/\sqrt{\det\nabla^2F(x_i)}$ over the minima $x_i$ with $F(z^*(x_i,S_k))>F(z^*(x_i,x_j))$, which here are all $x_i$ with $i>k$, divided by $\mathrm{cap}_{B_\varepsilon(x_j)}(S_k)$, up to a factor tending to $1$ as $\varepsilon\to0$.
- Extend this estimate, for the same radii, to the second alternative of that theorem, condition (6.6), for some or all of these $x_i$. The condition compares $F(z^*(x_i,x_j))-F(x_j)$ with $F(z^*(x_i,S_k))-F(x_i)$. For the contribution of $x_i$ to be negligible, the last step of the proof (after (6.15), p. 422) needs the first number to be the larger one. Check this reading against the printed condition, then prove the estimate under it.
- Determine how far both estimates extend to larger radii. The theorem in the source asks only for $\rho\ge\varepsilon$ and that no ball contains any other minimum or any saddle point of $F$. That is not enough: in dimension at least $2$ such a ball can meet $B_\varepsilon(x_j)$, so that the capacity in the denominator is not defined, and the estimate can also fail when the two balls are disjoint but close to each other. Find the separation that is needed, uniformly in $\varepsilon$.

1. The model: the reversible diffusion on $\mathbb{R}^d$ with confining potential ($F(x) \to +\infty$ as $|x| \to \infty$), its generator and invariant measure $e^{-F/\varepsilon}$, and assumptions (H1), (ND), (IB) with the definition of saddle points through gates (Definition 1.1).
4. Theorem 3.2 with several saddle points, a priori regularity estimates for mean times (Section 4), and the reduction to Eq. (3.3).
5. Separate target: the general closed targets $D$ of the source, characterized by its conditions relative to the saddle $z^*$ and the lower minima.

## Sources

- A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times, J. Eur. Math. Soc. 6 (2004), 399–424, Theorems 3.1 and 3.2, Eq. (3.3). <https://doi.org/10.4171/jems/14>
