# Duplantier–Sheffield KPZ scaling relation

For $\gamma$-Liouville quantum gravity with $0 \le \gamma < 2$, the Euclidean and quantum scaling exponents of a fractal independent of the GFF satisfy the KPZ relation.

Fix $\gamma \in [0, 2)$, let $h$ be the continuum zero-boundary GFF on a bounded simply connected planar domain $D$ with $\gamma$-LQG measure $\mu_h$, and fix a compact subset $\tilde{D}$ of $D$. If $X$ is a random subset of $D$ independent of $h$ and $X \cap \tilde{D}$ has [Euclidean scaling exponent](euclidean-and-quantum-scaling-exponents.md) $x \ge 0$, then $X \cap \tilde{D}$ has [quantum scaling exponent](euclidean-and-quantum-scaling-exponents.md) $\Delta$, where $\Delta$ is the non-negative solution of

$$
x = \frac{\gamma^2}{4}\Delta^2 + \left(1 - \frac{\gamma^2}{4}\right)\Delta.
$$

## Depends on

- [Euclidean and quantum scaling exponents of a random set](euclidean-and-quantum-scaling-exponents.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Conformal coordinate change for $\gamma$-Liouville quantum gravity measures](liouville-quantum-gravity-coordinate-change.md)

## Proof depends on

- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Circle averages of the planar GFF](circle-average-process-of-the-gff.md)

## Expansion

- First compare the statement, narrowed here to simply connected domains, and the planned steps below with Duplantier and Sheffield, Theorem 1.4, Rhodes and Vargas, Theorem 5.8, and Berestycki and Powell, Section 3.13.
- The case $\gamma=0$, in which $\mu_h$ is Lebesgue measure and $\Delta=x$.
- The reduction of the expected quantum volume to centres in a compact neighbourhood of $\tilde D$.
- The comparison of the radius of a quantum ball with a hitting time of the circle-average process.
- The change of measure that samples the centre from $\mu_h$, under which the circle-average process becomes a Brownian motion with drift $\gamma$.
- The moment of $\varepsilon^2$ at the hitting time of a Brownian motion with drift, which gives the quadratic relation.

## Sources

- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, [Springer](https://doi.org/10.1007/s00222-010-0308-1), Theorem 1.4.
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 5, Theorem 5.8.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 3, Section 3.13.
