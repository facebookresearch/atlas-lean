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

- Prove that, for critical Bernoulli($1/2$) site percolation on the triangular lattice of mesh $\delta$, the probability of an open crossing between the length-$m$ sides of an $m\times n$ discrete rectangle is bounded below by a positive constant depending only on $m/n$ (used without proof in Sun, 2011, §3.2, p. 173, citing L. Russo, *A note on percolation*, 1978, and P. D. Seymour and D. J. A. Welsh, *Percolation probabilities on the square lattice*, 1978).
- Prove that there are $p_0>0$ and $c_0$ such that, for critical Bernoulli($1/2$) site percolation on the triangular lattice of mesh $\delta$, every $w\in\mathbb C$ and every $\rho\ge c_0\delta$, the annulus centered at $w$ with radii $\rho$ and $3\rho$ contains a circuit of closed sites around $w$ with probability at least $p_0$ (not covered in Sun, 2011, §3.2).
- Prove that, for critical Bernoulli($1/2$) site percolation on the triangular lattice of mesh $\delta$, the events that the disjoint half-open annuli $\{z:3^jr\le|z-w|<3^{j+1}r\}$, $0\le j<k$, contain circuits of closed sites around $w$ are independent (not covered in Sun, 2011, §3.2).

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, §3.2, Theorem 3.7, p. 173, the annular consequence of the Russo–Seymour–Welsh estimate.
