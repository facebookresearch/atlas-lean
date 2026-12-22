# Rodrigues' formula and exponential coordinates of rotations

For $u \in \mathbb R^3$, let $[u]$ denote the skew-symmetric matrix defined by $[u]x = u \times x$.

1. **Rodrigues' formula.** For every unit vector $u$ and every real angle $\theta$, the matrix exponential satisfies

    $$R = \exp(\theta [u]) = I + \sin\theta\, [u] + (1-\cos\theta)[u]^2.$$

2. **Action of the rotation.** This matrix belongs to $\mathrm{SO}(3)$ and fixes $u$. For every $x \in \mathbb R^3$ with $u \cdot x = 0$,

    $$Rx = \cos\theta\,x + \sin\theta\,(u \times x).$$

3. **Exponential coordinates.** Every $R \in \mathrm{SO}(3)$ has a representation $R=\exp(\theta [u])$ with $u$ a unit vector and $0 \le \theta \le \pi$. For every such representation, $\operatorname{tr}R = 1+2\cos\theta$. If $R\ne I$ and $\operatorname{tr}R\ne -1$, the pair $(u,\theta)$ in this range is unique and

    $$[u] = \frac{R-R^\top}{2\sin\theta}.$$

## Sources

- K. M. Lynch and F. C. Park, [*Modern Robotics: Mechanics, Planning, and Control*](https://doi.org/10.1017/9781316661239), Cambridge University Press, 2017, §3.2.3. Page and equation numbers refer to the authors' [large-print preprint of the updated first edition, 30 December 2019](https://hades.mech.northwestern.edu/images/2/2e/MR-largefont-v2.pdf). Proposition 3.11, Eq. (3.51) on p. 82, gives Rodrigues' formula. Equation (3.54) on p. 84 gives the trace. The rotation logarithm algorithm on pp. 85–86 handles the identity and half-turns separately and recovers the axis in case (c), Eq. (3.61) on p. 86.
