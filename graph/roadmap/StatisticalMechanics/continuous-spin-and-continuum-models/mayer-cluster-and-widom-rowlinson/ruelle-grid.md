# Ruelle's square grid and boundary condition

For the planar Widom–Rowlinson gas with exclusion distance $R>0$ and common
activity $z>0$, put $\delta=R/(3\sqrt{2})$. Use the cells

$$
Q_i=\delta(i+[0,1)^2),\qquad i\in\mathbb Z^2.
$$

Let $\Lambda$ be a rectangle of $N=ab$ cells in $a$ columns and $b$ rows,
where $a,b$ are positive integers. Use the free weights restricted to
configurations with **no $B$ particle** in the first two or last two rows or
columns. Normalize after restriction; write $Z$ for this restricted partition
function and $P_\Lambda^A$ for the resulting law. If a side has at most four
cells, $B$ is excluded throughout.

Shade the block of nine cells with indices $j$ satisfying
$\|j-i\|_\infty\le 1$ for each $i$ with a $B$ particle in $Q_i$.
Let $S$ count the distinct shaded cells and $T$ the cells containing at least
one particle of either species. A cell cannot contain both species.

## Depends on

- [Free Widom–Rowlinson gas](widom-rowlinson-free-gas.md): weights before restricting the boundary strip.

## Sources

- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), p. 1040, left column (grid, boundary and shading), and p. 1041 (the variables $S$ and $T$). Cells are half-open here to assign points on grid lines uniquely.
