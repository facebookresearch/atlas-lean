# Full support of the weighted collision measure

Let $B:(0,\infty)\times[-1,1]\to[0,\infty)$ be a measurable elastic collision kernel.
Suppose $B(r,\cos\theta)>0$ for Lebesgue-almost every $(r,\theta)$ in
$(0,\infty)\times(0,\pi)$.

On $X=\mathbb R^3\times\mathbb R^3\times S^2$ write $r=|v-v_*|$ for the relative speed
and $\sigma$ for the outgoing direction. For $r>0$ set $k=(v-v_*)/r$ and
$\cos\theta=k\cdot\sigma$. On the diagonal $v=v_*$ take $k=\sigma$, hence $\theta=0$,
and set the collision rate to zero without evaluating $B$ at zero speed. Define

$$
d\mu_B=b(v,v_*,\sigma)\,dv\,dv_*\,d\sigma,\qquad
b(v,v_*,\sigma)=
\begin{cases}
B(r,k\cdot\sigma) & r>0,\\
0 & r=0.
\end{cases}
$$

Here $dv$ and $dv_*$ are Lebesgue measure and $d\sigma$ is surface area on the unit sphere.
Every nonempty open subset of $X$ in the product topology has positive $\mu_B$-measure,
including neighborhoods of diagonal collisions.

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md)
- [Surface measure of the unit sphere](../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Measure of a rectangle](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Expansion

Verify the transfer of the exceptional set in speed and angle to the collision space,
including the radial factor $r^2$ and the angular factor $\sin\theta$. Check that removing
the diagonal does not destroy positivity on any nonempty open set.

## Sources

The [collision conventions](elastic-boltzmann-collision-operator.md) fix the off-diagonal
rate. The full-support statement is derived here.
