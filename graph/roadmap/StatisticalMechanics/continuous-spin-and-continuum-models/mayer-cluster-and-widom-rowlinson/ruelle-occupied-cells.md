# Occupied and shaded cells at high activity

For each $R>0$ there exists a finite $z_*(R)>0$ such that, for every
$z>z_*(R)$ and every rectangle of $N$ cells with Ruelle's boundary condition,

$$
2\,\frac{\mathbb E_{P_\Lambda^A}S}{N}
< \frac{1}{484}
< \frac{\mathbb E_{P_\Lambda^A}T}{N}.
$$

Here $S$ counts cells shaded around $B$ particles and $T$ counts cells
occupied by either species, regardless of how many particles they contain.

## Depends on

- [Ruelle's grid and boundary condition](ruelle-grid.md): the cell counts and their law.

## Proof depends on

- [Mean shaded fraction](ruelle-shaded-fraction.md): upper bound tending to zero.
- [Free gas weights](widom-rowlinson-free-gas.md): the partition sum for configurations with fewer than $N/242$ occupied cells.

## Sources

- D. Ruelle, [*Existence of a Phase Transition in a Continuous Classical System*](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B33%5D.pdf), *Physical Review Letters* **27** (1971), p. 1041, right column, lower bound on $\langle T\rangle/N$ and final condition on $2\varphi$.
