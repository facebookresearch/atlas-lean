# Satisfiability of Cc over the regular closed sets and over the polygons of the plane is r.e.-hard

$\mathit{Sat}(\mathcal{C}c, \mathrm{RC}(\mathbb{R}^2))$ and $\mathit{Sat}(\mathcal{C}c, \mathrm{RCP}(\mathbb{R}^2))$, the sets of $\mathcal{C}c$-formulas satisfiable over the regular closed subsets and over the polygons of the plane (as on the page on [the languages and their satisfiability](languages-and-satisfiability.md)), are both r.e.-hard.

The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. A set $X$ of formulas is *r.e.-hard* when every [recursively enumerable](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md) set of natural numbers is [many-one reducible](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the set of codes of members of $X$.

## Remarks

The source states: "**Theorem 5.8.** *The problems $\mathit{Sat}(\mathcal{C}c, \mathsf{RC}(\mathbb{R}^2))$ and $\mathit{Sat}(\mathcal{C}c, \mathsf{RCP}(\mathbb{R}^2))$ are r.e.-hard.*" (p. A:28), and its proof begins: "Again, we proceed via a reduction of the Post correspondence problem (PCP), constructing, for any instance $\mathsf{W}$, a formula $\psi_{\mathsf{W}}$ with the property that the following are equivalent: (*i*) $\mathsf{W}$ is positive; (*ii*) $\psi_{\mathsf{W}}$ is satisfiable over $\mathsf{RCP}(\mathbb{R}^2)$; (*iii*) $\psi_{\mathsf{W}}$ is satisfiable over $\mathsf{RC}(\mathbb{R}^2)$." (p. A:28); on the Post correspondence problem it states "Fix finite alphabets $\mathsf{T}$ and $\mathsf{U}$, where $|\mathsf{T}| \geq 7$ and $|\mathsf{U}| \geq 2$." and "The set of positive PCP instances is known to be r.e.-complete [Post 1946], and remains so even under the restriction that $\mathsf{w}^k(t)$ is non-empty for every $t \in \mathsf{T}$." (p. A:10). The source defines neither a coding of formulas nor r.e.-hardness; the page adds the coding and the reading of r.e.-hardness above.

## Depends on

- [Regular closed sets and frames](regular-closed-sets-and-frames.md)
- [Polyhedra in ℝⁿ](polyhedra.md)
- [Topological logics with connectedness predicates and their satisfiability](languages-and-satisfiability.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Jordan Curve](../../../../../Topology/not-yet-classified/jordan-curve-separation.md)

## Sources

- R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, "Topological logics with connectedness over Euclidean spaces", *ACM Transactions on Computational Logic* 14(2), article 13, pp. 13:1–13:48, 2013, [doi:10.1145/2480759.2480765](https://doi.org/10.1145/2480759.2480765); read in the [authors' copy](https://titan.dcs.bbk.ac.uk/~roman/papers/acm-8.4.pdf) of the final version, typeset on 1 June 2013 with pages numbered A:1 to A:46, whose page, section and theorem numbers are used here: Section 2.5, p. A:10 (the Post correspondence problem), and Section 5, pp. A:19–A:38 (Jordan arcs and curves, Lemmas 5.1 to 5.7 and Theorem 5.8 with its proof).
