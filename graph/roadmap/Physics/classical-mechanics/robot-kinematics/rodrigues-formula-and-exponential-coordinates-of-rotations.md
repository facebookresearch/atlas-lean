# Rodrigues' formula and exponential coordinates of rotations

For $u \in \mathbb R^3$, let $[u]$ denote the skew-symmetric matrix defined by $[u]x = u \times x$.

1. **Rodrigues' formula.** For every unit vector $u$ and every real angle $\theta$, the matrix exponential satisfies

    $$R = \exp(\theta [u]) = I + \sin\theta\, [u] + (1-\cos\theta)[u]^2.$$

2. **Action of the rotation.** This matrix belongs to $\mathrm{SO}(3)$ and fixes $u$. For every $x \in \mathbb R^3$ with $u \cdot x = 0$,

    $$Rx = \cos\theta\,x + \sin\theta\,(u \times x).$$

3. **Exponential coordinates.** Every $R \in \mathrm{SO}(3)$ has a representation $R=\exp(\theta [u])$ with $u$ a unit vector and $0 \le \theta \le \pi$. For every such representation, $\operatorname{tr}R = 1+2\cos\theta$. If $R\ne I$ and $\operatorname{tr}R\ne -1$, the pair $(u,\theta)$ in this range is unique and

    $$[u] = \frac{R-R^\top}{2\sin\theta}.$$

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, §3.2.3 of the [3 May 2017 preprint](https://moodle.umontpellier.fr/pluginfile.php/1981857/mod_resource/intro/lynch_park.pdf#page=101). Pages 83–84 describe the rotation and give Rodrigues' formula in Proposition 3.11, Eq. (3.51). Equation (3.54) on p. 86 gives the trace. The rotation logarithm algorithm on pp. 87–88 handles the identity and half-turns separately and recovers the axis in case (c), Eq. (3.61) on p. 88.
