# Square partition circularity is at least 1.2886

Let $\mathcal P$ be a finite collection of closed convex polygons of positive area with pairwise disjoint interiors and union the unit square. The pieces may have vertices on its sides or in its interior, and intersections need not be whole edges. For each piece $P$, let $R(P)$ be the smallest enclosing-disk radius and $r(P)$ the largest inscribed-disk radius. The two disks need not have the same center. Then

$$
\Gamma(\mathcal P)=\max_{P\in\mathcal P}\frac{R(P)}{r(P)}\ge\frac{6443}{5000}=1.2886.
$$

The bound is on the maximum, not on every piece. The exact rational in the statement is smaller than the numerical lower bound reported in the source. The statement bounds the infimum of $\Gamma$ over all such partitions from below, without determining it or proving that a finite partition attains it.

## Depends on

- [Circularity of a convex partition](../circularity-of-a-convex-partition.md)

## Proof depends on

- [Interior-angle lower bound for a piece's circularity](../corner-angle-lower-bound-for-partition-circularity.md)

## Sources

- Mirela Damian and Joseph O’Rourke, [*Partitioning Regular Polygons into Circular Pieces I: Convex Partitions*](https://www.cccg.ca/proceedings/2003/27.pdf), Proceedings of the 15th Canadian Conference on Computational Geometry (2003), pp. 43–46, §4.3, Theorem 4 (published lower bound); [full version, arXiv:cs/0304023v1](https://arxiv.org/abs/cs/0304023v1), §5.3, Theorem 12 (corner and side junction argument).
