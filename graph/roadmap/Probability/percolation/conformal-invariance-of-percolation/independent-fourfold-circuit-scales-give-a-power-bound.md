# Independent fourfold circuit scales give a power bound for annulus crossings

Let $\delta>0$. Independently color each site of the triangular lattice
$\delta(\mathbb Z+e^{i\pi/3}\mathbb Z)$ open (black) or closed (white)
with probability $1/2$ each. For $w\in\mathbb C$ and $0<r<R$, consider
the Euclidean annulus

$$
\{u\in\mathbb C:r\le |u-w|\le R\}.
$$

Fix one color $a$, open or closed. Let $H_a(w;r,R)$ be the event that a
finite nearest-neighbor path of sites of color $a$, drawn with straight
edges, contains a subpath in the annulus joining its two boundary circles.
The subpath may start or end partway along an edge.

There are absolute constants $c,C,\varepsilon>0$ such that whenever
$r/\delta\ge c$ and $R/r\ge c$,

$$
\Pr\bigl(H_a(w;r,R)\bigr)\le C\left(\frac{r}{R}\right)^{\varepsilon}.
$$

The same constants work for each specified color, every mesh and every
center, including centers off the lattice.

## Depends on

- [Critical site percolation on the triangular lattice](critical-site-percolation-triangular-lattice.md)
- [The independent fair coloring law](critical-site-percolation-and-exploration/critical-law.md)

## Proof depends on

- [Graph-distance circuit barriers for offset Euclidean annuli](graph-distance-circuit-barriers-for-offset-euclidean-annuli.md)
- [Russo–Seymour–Welsh bound for black cycles in triangular lattice annuli](rsw-black-cycles-in-triangular-lattice-annuli.md)
- [Color symmetry for critical triangular site percolation](critical-site-percolation-and-exploration/critical-site-percolation-exploration.md)
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Grouping independent $\sigma$-algebras into disjoint blocks](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Finite intersections for independent functions](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-meas-bi-inter.md)

## Expansion

The scale count concerns disjoint graph-distance bands from $n$ to $3n$,
starting at $n=\lceil 4r/\delta\rceil$ and multiplying $n$ by four while
$4n\delta\le R$. Independence concerns the bands for one fixed color,
not the open and closed crossing events.

## Sources

- The bound is derived here from the Russo–Seymour–Welsh circuit estimate.
  For the annular consequence, see N. Sun,
  [*Conformally invariant scaling limits in planar critical percolation*](https://doi.org/10.1214/11-PS180),
  *Probability Surveys* 8 (2011), 155–209, §3.2, Theorem 3.7, p. 173 (not read; unverified).
- G. Grimmett, *Probability on Graphs: Random Processes on Graphs and
  Lattices*, 2nd edition, Cambridge University Press, 2018,
  [author's copy](https://www.statslab.cam.ac.uk/~grg1000/books/pgs2e-draft.pdf),
  §5.7, proof of Lemma 5.40, p. 120 (not read; unverified), for cycles
  in vertex-disjoint annuli around two nearby points.
