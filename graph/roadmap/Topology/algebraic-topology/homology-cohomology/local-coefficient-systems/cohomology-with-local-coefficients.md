# Singular cohomology with local coefficients

For a local system $\mathcal L$ on $X$, an $n$-cochain assigns to each
singular $n$-simplex $\sigma$ an element of the fibre at its first
vertex. The cochain group is the product of these fibres. When taking
the coboundary on a simplex, transport the value on the zeroth face
back along the first edge, and take the alternating sum with the values
on the other faces, which already lie in the first-vertex fibre.

The cohomology of this complex is $H^n(X;\mathcal L)$. In degree zero
it is the group of sections invariant under path transport. This
cochain complex is not defined by dualizing the homology groups with
local coefficients.

## Depends on

- [Local coefficient systems](local-coefficients.md)
- [Singular cohomology with coefficients](../singular-cohomology-and-cup-products/singular-cohomology-coefficients.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §3.H, “Local Coefficients,” singular cochains and sections.
