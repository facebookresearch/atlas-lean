# Interior-angle lower bound for a piece's circularity

Let $P$ be a convex polygon of positive area with an interior angle $\theta$ at a vertex, where $0<\theta<\pi$. Write $\gamma(P)$ for its smallest enclosing-disk radius divided by its largest inscribed-disk radius. Then

$$
\gamma(P)\geq \frac{1+\csc(\theta/2)}{2},
$$

where $\csc u=1/\sin u$. The centers of the two disks are not constrained to coincide.

## Depends on

- [Circularity of a convex partition](circularity-of-a-convex-partition.md)

## Proof depends on

The inscribed disk lies in the wedge formed by the two sides incident to the vertex. The distance from the vertex to its center is at least its radius divided by $\sin(\theta/2)$. An enclosing disk must contain both the vertex and the farthest point of the inscribed disk from that vertex.

## Expansion

Separate the disk-in-a-wedge distance estimate from the diameter estimate for a disk containing a point and a second disk. The latter only gives a lower bound on the enclosing radius; it does not require finding the enclosing disk's center.

## Sources

- Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry (2003), §1.1 and Table 1 (§1.2); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §2.2, Lemma 2.
