# Outward normals at the walls of truncated power cells

Let $c_1,\ldots,c_N$ be pairwise distinct centers in $\mathbb R^m$ with positive radii $r_i$, and let $i\ne j$. Write $C_i^{\pm}(r_i)=C_i^{\pm}\cap B(c_i,r_i)$ for the truncated nearest-point ($-$) and farthest-point ($+$) power cells for the weights $r_i^2$; each is a closed convex set, and a unit vector $\nu$ is an *outward normal* of such a set at a boundary point $x$ when $\langle\nu,y-x\rangle\le 0$ for every $y$ in the set. Let $x$ be a point of the wall $W_{ij}^{-}(c_i,r_i)$ with $\|x-c_i\|<r_i$ at which the boundary of $C_i^{-}(r_i)$ has a unique outward unit normal $\nu$. Then $\nu$ is a positive multiple of $c_j-c_i$. Let $x$ be a point of $W_{ij}^{+}(c_i,r_i)$ with $\|x-c_i\|<r_i$ at which the boundary of $C_i^{+}(r_i)$ has a unique outward unit normal $\nu$. Then $\nu$ is a negative multiple of $c_j-c_i$.

## Depends on

- [Truncated walls of power cells](truncated-walls-of-power-cells.md), for the walls $W_{ij}^{\pm}(c_i,r_i)$.
- [Farthest-point power cell](farthest-point-power-cell.md).
- [Nearest-point power cells](../../../../../ComputerScience/computational-geometry/voronoi-diagrams/power-diagram.md).

## Proof depends on

The proof is a direct computation: $C_i^{-}$ lies in the closed half-space $2\langle x, c_j - c_i\rangle \le |c_j|^2 - |c_i|^2 + r_i^2 - r_j^2$, whose boundary hyperplane contains the wall, and $C_i^{+}$ in the opposite one; it cites no outside theorem.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §3, p. 226, property (iv). The source states the property for a wall that is nonempty and does not say how the outward normal is read where the boundary of the truncated cell is not smooth, for example where the cell has empty interior or the wall meets the bounding sphere. The page states the sign at points of the wall interior to the ball where the outward unit normal is unique.
