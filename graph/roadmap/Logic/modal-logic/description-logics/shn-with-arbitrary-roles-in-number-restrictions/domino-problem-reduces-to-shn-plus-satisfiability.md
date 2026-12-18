# The domino problem reduces to SHN⁺ satisfiability with respect to terminologies and role hierarchies

A *domino system* $\mathcal{D} = (D, H, V)$ is an instance of the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) whose set $D = \{D_1, \dots, D_n\}$ of domino types is non-empty, with horizontally and vertically matching pairs $H, V \subseteq D \times D$. It *has a tiling* when that instance has a solution: a map $t : \mathbb{N} \times \mathbb{N} \to D$ with $(t(m, n), t(m + 1, n)) \in H$ and $(t(m, n), t(m, n + 1)) \in V$ for all $m, n \in \mathbb{N}$. The page assumes that domino systems are coded by natural numbers through a coding computable in both directions, in the sense of [SHN⁺ satisfiability](shn-plus-satisfiability.md). Then the set of codes of the domino systems that have a tiling is [many-one reducible](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the [satisfiability problem of SHN⁺](shn-plus-satisfiability.md), the set of codes of the triples $(C, \mathcal{R}, \mathcal{T})$ of an [SHN⁺ concept](shn-plus-concepts.md) $C$, a [role hierarchy](role-hierarchies.md) $\mathcal{R}$ and a [terminology](shn-plus-terminologies.md) $\mathcal{T}$ such that $C$ is satisfiable with respect to $\mathcal{T}$ and $\mathcal{R}$.

## Remarks

The source states the reduction after Definition 5.1, whose domino systems and tilings the statement above follows (Section 5, p. 252). After the axioms of its grid, it says that the construction is completed by axioms for the local compatibility conditions, which it takes from its reference [4], and by an axiom that makes every instance of $A$ an instance of some domino type, and that $A$ is then satisfiable with respect to all these axioms exactly when the grid has a compatible tiling (p. 253). The page reads the reduction as a many-one reduction between sets of codes and adds the coding of domino systems.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Satisfiability of SHN⁺ concepts with respect to a terminology and a role hierarchy](shn-plus-satisfiability.md)
- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Terminologies of SHN⁺ concepts](shn-plus-terminologies.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 5, pp. 252–253 (Definition 5.1, the reduction, Figure 5 and the axioms of the grid).
