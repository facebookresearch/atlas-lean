# Satisfiability of Bc over the regular closed sets and over the polygons of the plane is r.e.-hard

$\mathit{Sat}(\mathcal{B}c, \mathrm{RC}(\mathbb{R}^2))$ and $\mathit{Sat}(\mathcal{B}c, \mathrm{RCP}(\mathbb{R}^2))$, the sets of $\mathcal{B}c$-formulas satisfiable over the regular closed subsets and over the polygons of the plane (as on the page on [the languages and their satisfiability](languages-and-satisfiability.md)), are both r.e.-hard.

The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula. A set $X$ of formulas is *r.e.-hard* when every [recursively enumerable](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md) set of natural numbers is [many-one reducible](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the set of codes of members of $X$.

## Remarks

The source states: "**Theorem 5.10.** *The problems $\mathit{Sat}(\mathcal{B}c, \mathsf{RC}(\mathbb{R}^2))$ and $\mathit{Sat}(\mathcal{B}c, \mathsf{RCP}(\mathbb{R}^2))$ are r.e.-hard.*" (p. A:38), and its proof ends: "We have thus shown that if $\psi^c_{\mathsf{W}}$ is satisfiable over $\mathsf{RC}(\mathbb{R}^2)$ then $\mathsf{W}$ is positive, and, conversely, if $\mathsf{W}$ is positive then $\psi^c_{\mathsf{W}}$ is satisfiable over $\mathsf{RCP}(\mathbb{R}^2)$." (p. A:39). The source defines neither a coding of formulas nor r.e.-hardness; the page adds the coding and the reading of r.e.-hardness above.

## Depends on

- [Regular closed sets and frames](regular-closed-sets-and-frames.md)
- [Polyhedra in ℝⁿ](polyhedra.md)
- [Topological logics with connectedness predicates and their satisfiability](languages-and-satisfiability.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Satisfiability of Cc over the regular closed sets and over the polygons of the plane is r.e.-hard](contact-and-connectedness-in-the-plane.md)

## Sources

- R. Kontchakov, Y. Nenov, I. Pratt-Hartmann and M. Zakharyaschev, "Topological logics with connectedness over Euclidean spaces", *ACM Transactions on Computational Logic* 14(2), article 13, pp. 13:1–13:48, 2013, [doi:10.1145/2480759.2480765](https://doi.org/10.1145/2480759.2480765); read in the [authors' copy](https://titan.dcs.bbk.ac.uk/~roman/papers/acm-8.4.pdf) of the final version, typeset on 1 June 2013 with pages numbered A:1 to A:46, whose page, section and theorem numbers are used here: Section 3, the formula $\mathit{notC}$ in the proof of Theorem 3.3, pp. A:12–A:14, and Section 5, Theorem 5.8 and its proof, pp. A:28–A:38, and Theorem 5.10 and its proof, pp. A:38–A:39.
