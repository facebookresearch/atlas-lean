# The domino problem reduces to SHN⁺ satisfiability with respect to terminologies and role hierarchies

A *domino system* $\mathcal{D} = (D, H, V)$ is an instance of the [quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) whose set $D = \{D_1, \dots, D_n\}$ of domino types is non-empty, with horizontally and vertically matching pairs $H, V \subseteq D \times D$. It *has a tiling* when that instance has a solution: a map $t : \mathbb{N} \times \mathbb{N} \to D$ with $(t(m, n), t(m + 1, n)) \in H$ and $(t(m, n), t(m, n + 1)) \in V$ for all $m, n \in \mathbb{N}$. The page assumes that domino systems are coded by natural numbers through a coding computable in both directions, in the sense of [SHN⁺ satisfiability](shn-plus-satisfiability.md). Then the set of codes of the domino systems that have a tiling is [many-one reducible](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the [satisfiability problem of SHN⁺](shn-plus-satisfiability.md), the set of codes of the triples $(C, \mathcal{R}, \mathcal{T})$ of an [SHN⁺ concept](shn-plus-concepts.md) $C$, a [role hierarchy](role-hierarchies.md) $\mathcal{R}$ and a [terminology](shn-plus-terminologies.md) $\mathcal{T}$ such that $C$ is satisfiable with respect to $\mathcal{T}$ and $\mathcal{R}$.

## Remarks

Definition 5.1 of the source reads: "A domino system $\mathcal{D} = (D, H, V)$ consists of a non-empty set of domino types $D = \{D_1, \dots, D_n\}$, and of sets of horizontally and vertically matching pairs $H \subseteq D \times D$ and $V \subseteq D \times D$. The problem is to determine if, for a given $\mathcal{D}$, there exists a tiling of an $\mathbb{N} \times \mathbb{N}$ grid such that each point of the grid is covered with a domino type in $D$ and all horizontally and vertically adjacent pairs of domino types are in $H$ and $V$ respectively, i.e., a mapping $t : \mathbb{N} \times \mathbb{N} \to D$ such that for all $m, n \in \mathbb{N}$, $\langle t(m, n), t(m + 1, n)\rangle \in H$ and $\langle t(m, n), t(m, n + 1)\rangle \in V$." (p. 252). The source states the reduction: "This problem can be reduced to the satisfiability of $\mathcal{SHN}^+$-concepts" (p. 252), and, after the axioms of its construction, "It only remains to add axioms which encode the local compatibility conditions (as described in [4]) and to assert that $A$ is subsumed by the disjunction of all domino types. The $\mathcal{SHN}^+$-concept $A$ is now satisfiable w.r.t. the various axioms [...] iff there is a compatible tiling of the grid." (p. 253). The page reads the reduction as a many-one reduction between sets of codes and adds the coding of domino systems.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Satisfiability of SHN⁺ concepts with respect to a terminology and a role hierarchy](shn-plus-satisfiability.md)
- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Terminologies of SHN⁺ concepts](shn-plus-terminologies.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: Section 5, pp. 252–253 (Definition 5.1, the reduction, Figure 5 and the axioms of the grid).
