# Circularity of the normalized Figure 16 subdivision is below 1.304

Let $\mathcal Q$ be the [rational square subdivision from Figure 16](rational-square-subdivision-from-figure-16.md). Every piece $P$ has circularity $R(P)/r(P)<163/125$, so

$$
\Gamma(\mathcal Q)<\frac{163}{125}=1.304.
$$

The certificate applies only to the specified rational coordinates. It is not a certificate for [the strict 1.30 target](../finite-square-partition-with-circularity-below-1-30.md).

## Depends on

- [A rational square subdivision from Figure 16](rational-square-subdivision-from-figure-16.md)
- [Circularity of a convex partition](../circularity-of-a-convex-partition.md)

## Proof depends on

- [A closed ball in supporting halfspaces](closed-ball-in-supporting-halfspaces.md)
- [Enclosing a finite convex hull by a disk](enclosing-disk-of-a-finite-convex-hull.md)

## Expansion

Use the explicit positive inner and outer radii for each polygon. Pass from feasible radii to the infimum and supremum in the definitions of $R(P)$ and $r(P)$; neither witness needs to be an extremal disk. The last comparison is strict for every face.

## Sources

- Derived here from the [frozen rational data and exact replay](../../../../../../sources/square-partition-figure16/README.md), dataset SHA-256 `57235501adf1b2082886f5659a60a0c5e46693669f78b410f10a2a6174ad2183`, section “Why the disk checks bound circularity.” Damian–O’Rourke’s Figure 16 supplies the vector layout, not these numerical certificates.
