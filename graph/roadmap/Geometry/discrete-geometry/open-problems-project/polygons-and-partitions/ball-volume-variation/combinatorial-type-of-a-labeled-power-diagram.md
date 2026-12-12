# Combinatorial type of a labeled power diagram

Let $N\ge 1$ and take pairwise distinct centers $c=(c_1,\ldots,c_N)$ in $\mathbb R^m$ with positive radii $r_1,\ldots,r_N$ as the power weights. The nearest-point and farthest-point power cells $C_i^-(c)$ and $C_i^+(c)$ carry their [faces](faces-of-a-power-cell.md), each cut out by a set of labels.

**Definition.** The **combinatorial type** of the labeled power diagram of $c$ is the pair of maps

$$
S\longmapsto\dim\Bigl(C_i^{\pm}(c)\cap\bigcap_{j\in S}H_{ij}(c)\Bigr)\in\{-\infty,0,1,\ldots,m\},
$$

one for each sign and each site $i$, taken over all subsets $S\subseteq\{1,\ldots,N\}\setminus\{i\}$, with $\dim\emptyset=-\infty$. Two configurations have the **same combinatorial type** when these maps agree for both signs, every site and every subset: the same sets of labels cut out faces, and the faces they cut out have the same dimensions.

The type is a property of the labeled diagram, not of the diagram as a set: the labels are part of the data, so two configurations of the same type have their cells matched site by site and face by face.

## Depends on

- [Faces of a power cell](faces-of-a-power-cell.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).
- [Farthest-point power cell](farthest-point-power-cell.md).

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "Those values of $t$, where the combinatorial type of $C_i$ and $\bar C_i$ changes depends on a polynomial condition on the vertices of the Voronoi regions."

## Remarks

The source's claims beyond the definition above. The paper does not define the combinatorial type; it uses it for the data that stay fixed between the finitely many times at which the diagram changes, which is what the definition above records.
