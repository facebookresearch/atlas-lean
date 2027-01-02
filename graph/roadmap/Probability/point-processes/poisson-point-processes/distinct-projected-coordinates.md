# Distinct coordinates of a finite Poisson point process

Let $\eta$ be a Poisson point process with finite intensity $\nu$ on a measurable space $E$.
Let $g:E\to[0,1)$ be measurable for the Borel sets, with $\nu(g^{-1}(\{x\}))=0$ for every
$x\in[0,1)$. Then almost surely

$$
\eta(g^{-1}(\{x\}))\le 1\qquad\text{for all }x\in[0,1).
$$

The bound holds simultaneously, counting multiplicities. It includes the empty process.

## Depends on

- [Poisson point process with finite intensity](poisson-point-process.md)
- Borel sets and singleton fibers of a measurable function.

## Proof depends on

- [Mapping theorem](map-map.md)
- [Point counts of a Poisson point process are Poisson](map-apply-eq-poisson-measure.md)
- Half-open dyadic partitions of the unit interval and integration on a product space.

## Expansion

Check the countable description of the collision event using dyadic cells and the zero
measure of the diagonal under the square of the projected intensity.

## Sources

Derived here from the linked mapping theorem and the finite-intensity Poisson law.
