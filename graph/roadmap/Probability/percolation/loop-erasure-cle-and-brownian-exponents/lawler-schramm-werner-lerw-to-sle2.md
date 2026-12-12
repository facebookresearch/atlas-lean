# Lawler-Schramm-Werner: loop-erased random walk converges to SLE(2)

The scaling limit of loop-erased random walk in a planar domain is radial SLE with parameter two, and the uniform spanning tree Peano curve converges to SLE with parameter eight.

**Theorem (Lawler–Schramm–Werner).** Let $D\subsetneq\mathbb C$ be a simply connected domain containing $0$, with $\partial D$ a Jordan curve (or more generally a simply connected domain whose boundary is approximated by lattice domains). For $\delta>0$ let $\gamma_\delta$ be the loop-erasure of simple random walk on $\delta\mathbb Z^2$ started at $0$ and stopped on exiting the lattice approximation $D_\delta$ of $D$, traversed from the boundary to $0$. Then $\gamma_\delta$ converges in distribution, as $\delta\to0$, to the trace of radial $\mathrm{SLE}_2$ in $D$ from a random boundary point (distributed as harmonic measure from $0$) to $0$, in the topology of uniform convergence of curves modulo reparametrization. Moreover, for a Jordan domain $D$ with two boundary arcs and the uniform spanning tree on $D_\delta$ with wired boundary on one arc and free on the other, the Peano curve winding between the tree and its dual converges to chordal $\mathrm{SLE}_8$.

## Expansion

Introduce discrete harmonic observables for loop-erased walk, given by ratios of discrete Poisson kernels, that are martingales for the growing path. Prove their convergence to continuum harmonic functions and deduce that the Loewner driving function of any subsequential limit is a continuous martingale with quadratic variation 2t, i.e. Brownian motion with variance two. Establish tightness of the curves via a priori crossing estimates and identify the limit as SLE_2 through Schramm's characterization. Treat the Peano curve similarly with a different observable.

## Depends on

- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Spanning Trees](../../random-walks/free-spanning-forests/spanning-trees.md)

## Proof depends on

- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Rohde–Schramm theorem on existence of the chordal $\mathrm{SLE}_\kappa$ trace](../schramm-loewner-evolution/rohde-schramm-existence-of-sle-trace.md)
- [Lévy's characterization of multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/levy-characterization-of-brownian-motion.md)

## Sources

- G. F. Lawler, O. Schramm and W. Werner, Conformal invariance of planar loop-erased random walks and uniform spanning trees, Annals of Probability 32 (2004), 939-995, <https://doi.org/10.1214/aop/1079021469>.
