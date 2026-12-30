# Two-variable sentences characterizing grids make two-variable logic undecidable

Within a class of structures, suppose a two-variable sentence is true in an expansion of the plane grid and, for each positive integer $n$, in an expansion of some torus grid with side divisible by $n$, and that all of its models in the class are grid-like. Then neither satisfiability nor finite satisfiability of two-variable sentences over the class is decidable.

Let $I$ be a set of special binary symbols, each with a prescribed class of interpretations (for example, linear orders), and let $\mathcal C$ be the class of all structures, over relational signatures of unary and binary symbols that contain $I$, in which every symbol of $I$ has a prescribed interpretation and all other symbols are interpreted arbitrarily, as for the logics $\mathrm{FO}^2(I)$ of [two-variable logic](two-variable-logic-and-its-counting-extension.md). A sentence is *satisfiable over* $\mathcal C$ if it has a model in $\mathcal C$, and *finitely satisfiable over* $\mathcal C$ if it has a finite one. Let $H$ and $V$ be binary symbols outside $I$.

**Lemma (Otto; Kieroński).** Suppose there is an $\mathrm{FO}^2$ sentence $\eta$ over a signature containing $I$, $H$ and $V$ with the following properties:

1. the grid $\mathcal G_{\mathbb Z}$ on $\mathbb Z \times \mathbb Z$ can be expanded, keeping its domain and its relations $H$ and $V$, to a structure in $\mathcal C$ satisfying $\eta$;
2. for every integer $n \ge 1$ there is an integer $k \ge 1$ such that the torus grid $\mathcal G_{kn}$ can be expanded in the same way to a structure in $\mathcal C$ satisfying $\eta$;
3. every model of $\eta$ in $\mathcal C$ is [grid-like](grid-like-structures.md).

Then neither satisfiability nor finite satisfiability of $\mathrm{FO}^2$ sentences over $\mathcal C$ is decidable. Moreover, $\mathrm{FO}^2$ is a *conservative reduction class* over $\mathcal C$: there is a computable map $T$ from first-order sentences to $\mathrm{FO}^2$ sentences such that every first-order sentence $\theta$ has a model if and only if $T(\theta)$ is satisfiable over $\mathcal C$, and has a finite model if and only if $T(\theta)$ is finitely satisfiable over $\mathcal C$. If only properties 1 and 3 hold, satisfiability over $\mathcal C$ is still undecidable.

## Depends on

- [Two-variable logic and its counting extension](two-variable-logic-and-its-counting-extension.md)
- [Grid-like structures](grid-like-structures.md)
- [The torus grid](../local-first-order-logic-with-data/undecidability-with-two-data-values/torus-grid.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Periodic tiling and failure to tile are recursively inseparable](../guarded-and-fluted-fragments/periodic-tiling-and-failure-to-tile-are-inseparable.md)
- [A domino criterion for conservative reduction classes](../guarded-and-fluted-fragments/domino-criterion-for-conservative-reductions.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)

## Sources

- E. Kieroński, "Decidability issues for two-variable logics with several linear orders", in *Computer Science Logic (CSL 2011)*, Leibniz International Proceedings in Informatics 12, Schloss Dagstuhl, 2011, pp. 337–351, doi:[10.4230/LIPIcs.CSL.2011.337](https://doi.org/10.4230/LIPIcs.CSL.2011.337): Section 2.1, Lemma 3 (p. 339), stated without proof as an adaptation of Otto's criterion.
- M. Otto, "Two variable first-order logic over ordered domains", *Journal of Symbolic Logic* 66(2), 2001, pp. 685–702, doi:[10.2307/2695037](https://doi.org/10.2307/2695037); read in the author's preprint [copy](https://www2.mathematik.tu-darmstadt.de/~otto/papers/fotord.ps) (22 pp.), whose numbering and pages are used here: Section 2.1, domino systems, the tiling sentence (1) and Theorem 2.1 with the paragraph after it (pp. 6–7), and Section 2.2, Definition 2.2(b) and Lemma 2.3 with its proof (pp. 8–9).
