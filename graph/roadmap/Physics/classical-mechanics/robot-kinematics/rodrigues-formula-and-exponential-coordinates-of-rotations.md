# Rodrigues' formula and exponential coordinates of rotations

For $u \in \mathbb R^3$, let $[u]$ denote the skew-symmetric matrix defined by $[u]x = u \times x$.

1. **Rodrigues' formula.** For every unit vector $u$ and every real angle $\theta$, the matrix exponential satisfies

    $$R = \exp(\theta [u]) = I + \sin\theta\, [u] + (1-\cos\theta)[u]^2.$$

2. **Action of the rotation.** This matrix belongs to $\mathrm{SO}(3)$ and fixes $u$. For every $x \in \mathbb R^3$ with $u \cdot x = 0$,

    $$Rx = \cos\theta\,x + \sin\theta\,(u \times x).$$

3. **Exponential coordinates.** Every $R \in \mathrm{SO}(3)$ has a representation $R=\exp(\theta [u])$ with $u$ a unit vector and $0 \le \theta \le \pi$. For every such representation, $\operatorname{tr}R = 1+2\cos\theta$. If $R\ne I$ and $\operatorname{tr}R\ne -1$, the pair $(u,\theta)$ in this range is unique and

    $$[u] = \frac{R-R^\top}{2\sin\theta}.$$

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [December 2019 preprint of the updated first edition](https://hades.mech.northwestern.edu/images/2/25/MR-v2.pdf), §3.2.3, Proposition 3.11 and Eq. (3.51) for the exponential and its geometric action, Eq. (3.54) for the trace, and the rotation logarithm algorithm including Eq. (3.61) for recovering the axis.
