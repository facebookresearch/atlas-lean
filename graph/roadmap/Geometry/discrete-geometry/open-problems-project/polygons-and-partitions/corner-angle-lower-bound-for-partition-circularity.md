# Interior-angle lower bound for a piece's circularity

Let $P$ be a convex polygon of positive area with an interior angle $\theta$ at a vertex, where $0<\theta<\pi$. Write $\gamma(P)$ for its smallest enclosing-disk radius divided by its largest inscribed-disk radius. Then

$$
\gamma(P)\geq \frac{1+\csc(\theta/2)}{2},
$$

where $\csc u=1/\sin u$. The centers of the two disks are not constrained to coincide.

## Depends on

- [Circularity of a convex partition](circularity-of-a-convex-partition.md)

## Proof depends on

## Remarks

**The source's claims beyond the statement above.**

Damian and O’Rourke, CCCG 2003, §1.2: "The square is an interesting intermediate case. Here the one-piece partition is not optimal, but nor is the trivial lower bound approachable. So $\gamma^*\in(\gamma_{90^\circ},\gamma_1)$." §4: "the one-angle lower bound of $\gamma_{90^\circ}=1.20711$ (Table 1) cannot be approached."

Here $\gamma^*$ is the [optimal circularity](optimal-circularity-of-a-square-partition.md) $\gamma_*$ of a convex partition of the unit square, $\gamma_1=\sqrt{2}$ is the circularity of the square as a single piece, and $\gamma_{90^\circ}=(1+\sqrt{2})/2$ is the bound above at $\theta=\pi/2$.

The [square corner-neighbor lower bound](square-corner-neighbor-circularity-bound.md) states a larger lower bound for every finite convex partition of the unit square.

## Sources

- Mirela Damian and Joseph O’Rourke, *Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*, Proceedings of the 15th Canadian Conference on Computational Geometry (2003), §1.1 and Table 1 (§1.2); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §2.2, Lemma 2.
