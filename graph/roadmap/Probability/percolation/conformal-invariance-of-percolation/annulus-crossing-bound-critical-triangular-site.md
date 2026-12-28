# Annulus-crossing bound for critical triangular site percolation

Use independent Bernoulli($1/2$) site percolation on the triangular lattice of mesh $\delta$. For an annulus centered at $w\in\mathbb C$ with inner radius $r$ and outer radius $R$, a crossing is an open path joining its two boundary components. There are constants $c,C,\varepsilon>0$ such that, for $R/r\ge c$ and $r/\delta\ge c$,

$$
\Pr(\text{open crossing of the annulus})\le C(r/R)^\varepsilon.
$$

The constants are independent of the mesh, center and radii in this range. The same bound holds for a path of closed sites by color symmetry at parameter $1/2$.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](critical-site-percolation-triangular-lattice.md)

## Proof depends on

- [Russo–Seymour–Welsh bound for black cycles in annuli of the triangular lattice](rsw-black-cycles-in-triangular-lattice-annuli.md), for closed cycles, by the symmetry of the two colours.
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md) and [grouping independent σ-algebras into disjoint blocks](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md), for events that concern disjoint annuli.

## Expansion

A good expansion starts by checking the statement against Theorem 3.7 of the first source below, with its range of radii and its notion of a crossing. It then has pages for

- the comparison of an annulus with an arbitrary centre in the plane with the annuli of the lattice in graph distance around a vertex;
- the planar fact that a path of sites from the inside to the outside of a cycle of sites has a site in common with it;
- the number of disjoint lattice annuli between the two radii, and the bound that independence gives.

## Sources

- N. Sun, [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180), *Probability Surveys* 8 (2011), 155–209, §3.2, Theorem 3.7, p. 173, the annular consequence of the Russo–Seymour–Welsh estimate (not read; unverified).
- G. Grimmett, *Probability on Graphs: Random Processes on Graphs and Lattices*, 2nd edition, Cambridge University Press, 2018, author's copy at <https://www.statslab.cam.ac.uk/~grg1000/books/pgs2e-draft.pdf>, whose page numbers are used: §5.7, proof of Lemma 5.40, p. 120, where cycles in vertex-disjoint annuli around two nearby points are used. The bound above is derived here from the Russo–Seymour–Welsh bound.
