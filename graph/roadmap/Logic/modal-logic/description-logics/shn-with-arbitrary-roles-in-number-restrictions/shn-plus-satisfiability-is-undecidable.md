# Satisfiability of SHN⁺ concepts with respect to terminologies and role hierarchies is undecidable

With the concept names, the role names and the coding of [SHN⁺ satisfiability](shn-plus-satisfiability.md), the set of codes of the triples $(C, \mathcal{R}, \mathcal{T})$ of an [SHN⁺ concept](shn-plus-concepts.md) $C$, a [role hierarchy](role-hierarchies.md) $\mathcal{R}$ and a [terminology](shn-plus-terminologies.md) $\mathcal{T}$ such that $C$ is satisfiable with respect to $\mathcal{T}$ and $\mathcal{R}$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "This problem can be reduced to the satisfiability of $\mathcal{SHN}^+$-concepts, and the undecidability of the domino problem implies undecidability of satisfiability of $\mathcal{SHN}^+$-concepts." (Section 5, p. 252), and closes Section 5 with "The $\mathcal{SHN}^+$-concept $A$ is now satisfiable w.r.t. the various axioms [...] iff there is a compatible tiling of the grid." (p. 253). The page states the undecidability of satisfiability with respect to a terminology and a role hierarchy, the form that sentence gives, with the names and the coding that [SHN⁺ satisfiability](shn-plus-satisfiability.md) adds.

The source's claims beyond the statement above. The elided words of that sentence are "(which can be internalised as described in Lemma 2.3)" (p. 253), and Lemma 2.3 reads: "Let $\mathcal{T}$ be a terminology, $\mathcal{R}$ a role hierarchy, and $C$, $D$ $\mathcal{SHIF}$-concepts, [...] Then $C$ is satisfiable w.r.t. $\mathcal{T}$ and $\mathcal{R}$ iff $C \sqcap C_{\mathcal{T}} \sqcap \forall U.C_{\mathcal{T}}$ is satisfiable w.r.t. $\mathcal{R}_U$." (p. 242). The abstract states: "We investigate the limits of decidability for this family of DLs, showing that relaxing the constraints placed on the kinds of roles used in number restrictions leads to the undecidability of all inference problems." (p. 239).

## Depends on

- [Satisfiability of SHN⁺ concepts with respect to a terminology and a role hierarchy](shn-plus-satisfiability.md)
- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Terminologies of SHN⁺ concepts](shn-plus-terminologies.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [The domino problem reduces to SHN⁺ satisfiability with respect to terminologies and role hierarchies](domino-problem-reduces-to-shn-plus-satisfiability.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: the abstract, p. 239, Lemma 2.3, p. 242, and Section 5, pp. 252–253.
