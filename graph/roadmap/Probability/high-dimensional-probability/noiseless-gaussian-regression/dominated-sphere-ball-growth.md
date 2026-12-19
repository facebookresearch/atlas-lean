# Ball growth for a measure dominated by spherical probability

Let $d\ge 1$ be an integer and let $\sigma_d$ be normalized surface measure on the unit sphere $S^{d-1}\subset\mathbb R^d$. Suppose a measure $\nu$ on this sphere satisfies $\nu\le H\sigma_d$ for a real $H\ge 0$.

For every integer $0\le a\le d-1$, every $z\in\mathbb R^d$ and every real $t>0$,

$$
\nu\{s\in S^{d-1}:\|s-z\|_2\le t\}\le 3\cdot 4^d H t^a.
$$

## Depends on

- [Unit sphere](unit-sphere.md)
- [Uniform probability on the sphere](sphere-law.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Total mass of the spherical law](is-probability-measure-sphere-law.md)
- The spherical cap estimate for radii at most one (`sphereLaw_cap_raw`).

## Sources

- Gaussian replacement, [`OAI.CurrentProjection.dominatedSphere_growth`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L142-L151) (Lean, revision `3344da59`).
- [Spherical cap and uniform growth estimates](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianReplacement/Sphere.lean#L84-L140).
