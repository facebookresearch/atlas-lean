# Seese's theorem on decidable MSO theories

If the monadic second-order theory with edge-set quantification of a class of finite graphs is decidable, then the class has bounded tree-width; Courcelle's theorem gives decidability for the full class of graphs of each fixed tree-width bound.

**Theorem (Seese, 1991).** Let $\mathcal K$ be a class of finite simple graphs and let $\mathrm{MSO}_2$ be monadic second-order logic over graphs viewed as incidence structures, with quantification over sets of vertices and sets of edges. If the $\mathrm{MSO}_2$-theory of $\mathcal K$, the set of $\mathrm{MSO}_2$-sentences true in every member of $\mathcal K$, is decidable, then there is $k \in \mathbb N$ such that every graph in $\mathcal K$ has tree-width at most $k$. For comparison, Courcelle proved that for each $k$ the $\mathrm{MSO}_2$-theory of the class of all graphs of tree-width at most $k$ is decidable; this does not give a converse of Seese's theorem for arbitrary classes: the class of edgeless graphs whose number of vertices lies in a nonrecursive set $A$ has tree-width $0$, but its theory decides membership in $A$, since for each $n$ it contains the sentence 'the graph does not have exactly $n$ vertices' iff $n \notin A$. The page on [finite satisfiability on graph classes of unbounded tree-width](../../../../Logic/model-theory/undecidable-theories/monadic-second-order-theories/mso-on-graph-classes-of-unbounded-tree-width.md) states Seese's theorem in the equivalent form that for a class of unbounded tree-width it is undecidable whether an $\mathrm{MSO}_2$-sentence holds in some member.

## Expansion

If $\mathcal K$ has unbounded tree-width then, by the excluded grid theorem, every square grid is a minor of some member of $\mathcal K$. Seese uses a uniform $\mathrm{MSO}_2$ interpretation with set parameters: a fixed formula, given sets of vertices and edges describing the branch sets and the selected edges, defines a grid minor of the graph together with its rows and columns. A tiling problem (does some square grid admit a tiling with given tile types and boundary conditions) can then be expressed by an $\mathrm{MSO}_2$ sentence asserting the existence of such parameters and of a correct tiling; this sentence holds in some member of $\mathcal K$ iff the tiling problem has a solution, so the theory of $\mathcal K$ (which contains the negation of the sentence iff no member satisfies it) would decide an undecidable tiling problem.

Key unstated prerequisites needed before this node is ready for formalization:

- The excluded grid theorem
- Uniform MSO$_2$ interpretation of grid minors with set parameters
- Undecidability of tiling problems for square grids

## Depends on

- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Grid theorem (Robertson–Seymour)](../../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Sources

- D. Seese, "The structure of the models of decidable monadic theories of graphs", Annals of Pure and Applied Logic 53(2) (1991), 169–195, [doi:10.1016/0168-0072(91)90054-P](https://doi.org/10.1016/0168-0072%2891%2990054-P) (main theorem).
