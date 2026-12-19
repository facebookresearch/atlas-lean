# Bramson-Williams state-space collapse and multiclass heavy-traffic limits

State-space collapse of the fluid model reduces heavy-traffic limits of multiclass networks to a reflected Brownian motion for the workload.

**Theorem (Bramson–Williams).** Consider a sequence of open multiclass queueing networks with $J$ stations and $K$ classes under a fixed head-of-the-line discipline, with diffusion-scaled workload process $\hat W^n$, queue-length process $\hat Q^n$ and cumulative-idleness (regulator) process $\hat Y^n$, related by $\hat W^n=\hat X^n+G\hat Y^n$, where $\hat X^n$ is the diffusion-scaled netput process built from the primitives and $G$ is the $J\times J$ workload reflection matrix determined by the network data. Assume:

1. (heavy traffic, primitives and initial workload) the nominal loads satisfy $\sqrt n(1-\rho^n_j)\to\theta_j\in\mathbb R$, and, since $\hat Y^n(0)=0$ so that $\hat X^n(0)=\hat W^n(0)$, the netput converges jointly with its initial value: $\hat X^n\Rightarrow\bigl(w_0+B(t)-\theta t\bigr)_{t\ge0}$ in $D([0,\infty);\mathbb R^J)$, where $w_0$ is a random vector in $[0,\infty)^J$ and $B$ is a Brownian motion started at $0$, independent of $w_0$, with positive definite covariance matrix $\Gamma$;
2. (initial conditions) $\hat Q^n(0)-\Delta\hat W^n(0)\to0$ in probability, and the diffusion-scaled initial residual times tend to zero in probability;
3. (state-space collapse for the fluid model) every fluid model solution converges, uniformly over initial states of norm at most one, to the invariant manifold $\{q=\Delta w\}$, for a fixed $K\times J$ lifting matrix $\Delta$;
4. $G$ is completely-$\mathcal S$ (every principal submatrix $G'$ admits a vector $v\ge0$ with $G'v>0$ componentwise).

Under 3, the regulator satisfies the approximate complementarity condition: each $\hat Y^n_j$ is nondecreasing, starts at $0$, and increases only at times when $\hat W^n_j\le\delta_n$, for random $\delta_n\to0$ in probability. Under 1 and 4, by the Taylor–Williams theorem, there is a semimartingale reflecting Brownian motion $\tilde W$ in $[0,\infty)^J$ with data $(w_0,-\theta,\Gamma,G)$, unique in law. Then $(\hat W^n,\hat Q^n)$ converges in distribution to $(\tilde W,\Delta\tilde W)$. Bramson verifies hypothesis 3 for FIFO Kelly-type networks and for networks under head-of-the-line proportional processor sharing.

## Expansion

The proof breaks into three sub-nodes: (1) the definition of a semimartingale reflecting Brownian motion in the orthant with data (w_0, -theta, Gamma, G) and the Taylor-Williams existence and uniqueness theorem for positive definite Gamma and completely-S G; (2) Williams's invariance principle, stating that processes W^n = X^n + G Y^n with X^n converging to a Brownian motion with drift, Y^n nondecreasing and increasing only when W^n is within delta_n of the faces, converge to that SRBM; and (3) Bramson's theorem that uniform attraction of the fluid model to its invariant manifold implies diffusion-scale state-space collapse, proved by a multiplicative argument over short time intervals and yielding the approximate complementarity of the regulator. Combine them with tightness in the Skorokhod space.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Skorokhod space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)

## Proof depends on

- [Weak convergence in $C([0,1])$ and $D([0,1])$ via Prokhorov tightness](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/prokhorov-tightness-bridge-c-and-d.md)
- [Skorokhod space](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)

## Sources

- M. Bramson, State space collapse with application to heavy traffic limits for multiclass queueing networks, Queueing Systems 30 (1998), 89-140, <https://doi.org/10.1023/A:1019160803783>.
- R. J. Williams, Diffusion approximations for open multiclass queueing networks: sufficient conditions involving state space collapse, Queueing Systems 30 (1998), 27-88, <https://doi.org/10.1023/A:1019108819713>.
- R. J. Williams, An invariance principle for semimartingale reflecting Brownian motions in an orthant, Queueing Systems 30 (1998), 5-25, <https://doi.org/10.1023/A:1019156702875>.
- L. M. Taylor and R. J. Williams, Existence and uniqueness of semimartingale reflecting Brownian motions in an orthant, Probability Theory and Related Fields 96 (1993), 283-317, <https://doi.org/10.1007/BF01292674>.
