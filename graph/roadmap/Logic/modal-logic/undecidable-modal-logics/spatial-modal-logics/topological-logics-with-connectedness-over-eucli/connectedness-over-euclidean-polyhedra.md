# Satisfiability of Bc over the polyhedra of ℝⁿ is r.e.-hard for every n ≥ 2

For every $n \geq 2$, $\mathit{Sat}(\mathcal{B}c, \mathrm{RCP}(\mathbb{R}^n))$, the set of $\mathcal{B}c$-formulas satisfiable over the polyhedra of $\mathbb{R}^n$ (as on the page on [the languages and their satisfiability](languages-and-satisfiability.md)), is r.e.-hard.

The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. A set $X$ of formulas is *r.e.-hard* when every [recursively enumerable](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md) set of natural numbers is [many-one reducible](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the set of codes of members of $X$.

## Remarks

Among its results the source lists (i) undecidability of satisfiability for $\mathcal{B}c$ over $\mathsf{RCP}(\mathbb{R}^n)$ for every $n \geq 2$ (p. A:2), and it announces that its Section 4 proves $\mathcal{C}c$, $\mathcal{C}c^\circ$ and $\mathcal{B}c$, but not $\mathcal{B}c^\circ$, r.e.-hard over $\mathsf{RCP}(\mathbb{R}^n)$ for every $n \geq 2$ (p. A:6). It remarks that every Euclidean space $\mathbb{R}^n$ with $n \geq 1$ is locally connected, which is obvious, and unicoherent, which is far less so [Kuratowski 1928] (p. A:7), and that $(\mathbb{R}^n, \mathsf{RCP}(\mathbb{R}^n))$ is evidently finitely decomposible, a product of half-spaces being always connected (p. A:8). The source defines neither a coding of formulas nor r.e.-hardness; the page adds the coding and the reading of r.e.-hardness above.

## Depends on

- [Polyhedra in ℝⁿ](polyhedra.md)
- [Topological logics with connectedness predicates and their satisfiability](languages-and-satisfiability.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Satisfiability of Bc over a class of unicoherent, finitely decomposable frames with a member on some ℝⁿ, n ≥ 2, containing all polyhedra is r.e.-hard](connectedness-over-unicoherent-frames.md)
- [Unicoherent and finitely decomposable frames](unicoherent-and-finitely-decomposable-frames.md)

## Sources

- R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, "Topological logics with connectedness over Euclidean spaces", *ACM Transactions on Computational Logic* 14(2), article 13, pp. 13:1–13:48, 2013, [doi:10.1145/2480759.2480765](https://doi.org/10.1145/2480759.2480765); read in the [authors' copy](https://titan.dcs.bbk.ac.uk/~roman/papers/acm-8.4.pdf) of the final version, typeset on 1 June 2013 with pages numbered A:1 to A:46, whose page, section and theorem numbers are used here: Section 1, pp. A:2 and A:6 (the results), Sections 2.1 and 2.2, pp. A:7–A:8 (unicoherence of $\mathbb{R}^n$ and finite decomposability of $\mathsf{RCP}(\mathbb{R}^n)$), and Section 4, Corollary 4.3, p. A:19.
