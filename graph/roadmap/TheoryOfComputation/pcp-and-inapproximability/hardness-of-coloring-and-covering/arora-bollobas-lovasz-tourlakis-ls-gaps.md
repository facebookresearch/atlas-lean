# Arora–Bollobás–Lovász–Tourlakis: Lovász–Schrijver integrality gaps for vertex cover

Arora, Bollobás, Lovász and Tourlakis showed that logarithmically many rounds of the Lovász–Schrijver hierarchy still leave an integrality gap close to two for vertex cover.

**Theorem (Arora–Bollobás–Lovász–Tourlakis, 2006).** For every $\varepsilon > 0$ there are $c > 0$ and graphs $G_n$ on $n$ vertices (sparse graphs of large girth) such that after $c \log n$ rounds of the Lovász–Schrijver $\mathrm{LS}$ lift-and-project operator applied to the standard vertex cover linear relaxation of $G_n$, the minimum of $\sum_v x_v$ over the resulting polytope is at most $(1/2 + \varepsilon) n$, while every vertex cover of $G_n$ has at least $(1 - \varepsilon) n$ vertices. Thus the integrality gap after $\Omega(\log n)$ rounds is at least $2 - O(\varepsilon)$.

## Expansion

Take random-like graphs of girth $\Omega(\log n)$ in which every vertex cover is almost everything. The fractional point $x_v = 1/2 + \varepsilon$ is shown to survive $r$ rounds by exhibiting, for each vertex, protection matrices whose columns are again feasible after conditioning; since the graph is locally a tree up to radius about the girth, conditioning on a vertex propagates along tree-like neighbourhoods by splitting into explicit local distributions, and the high girth keeps these propagations from interacting for $\Omega(\log n)$ rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Lovász–Schrijver $\mathrm{LS}$ operator and protection matrices certifying membership after one round.
- Existence of graphs of logarithmic girth with vertex cover number close to $n$.

## Depends on

- [Lovász–Schrijver matrix lift-and-project operators](../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/lovasz-schrijver-matrix-lift-operators.md)

## Proof depends on

- [Lovász–Schrijver matrix lift-and-project operators](../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/lovasz-schrijver-matrix-lift-operators.md)

## Sources

- S. Arora, B. Bollobás, L. Lovász and I. Tourlakis, "Proving integrality gaps without knowing the linear program", Theory of Computing 2 (2006), 19–51, [doi:10.4086/toc.2006.v002a002](https://doi.org/10.4086/toc.2006.v002a002) (main theorem, stated in the abstract and Section 1).
