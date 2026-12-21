# Annulus-crossing bound for critical triangular site percolation

Use independent Bernoulli($1/2$) site percolation on the triangular lattice of mesh $\delta$. For an annulus centered at $w\in\mathbb C$ with inner radius $r$ and outer radius $R$, a crossing is an open path joining its two boundary components. There are constants $c,C,\varepsilon>0$ such that, for $R/r\ge c$ and $r/\delta\ge c$,

$$
\Pr(\text{open crossing of the annulus})\le C(r/R)^\varepsilon.
$$

The constants are independent of the mesh, center and radii in this range. The same bound holds for a path of closed sites by color symmetry at parameter $1/2$.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)

## Proof depends on

- [FKG inequality for increasing events](../../correlation-inequalities/harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality-events.md), for the correlation step that combines Russo–Seymour–Welsh crossings.

## Expansion

- Add pages, each with its source, for the inputs of the proof that no page states: the Russo–Seymour–Welsh lower bound for critical site percolation on the triangular lattice (Sun's references [23, 47] for Theorem 3.7); and the independence of the crossing events over the disjoint annuli of fixed modulus that fit between radii $r$ and $R$, which turns the single-annulus bound into the factor $(r/R)^\varepsilon$.

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, §3.2, Theorem 3.7, p. 173, the annular consequence of the Russo–Seymour–Welsh estimate.
