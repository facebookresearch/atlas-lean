# Satisfiability of SHN⁺ concepts with respect to terminologies and role hierarchies is undecidable

With the concept names, the role names and the coding of [SHN⁺ satisfiability](shn-plus-satisfiability.md), the set of codes of the triples $(C, \mathcal{R}, \mathcal{T})$ of an [SHN⁺ concept](shn-plus-concepts.md) $C$, a [role hierarchy](role-hierarchies.md) $\mathcal{R}$ and a [terminology](shn-plus-terminologies.md) $\mathcal{T}$ such that $C$ is satisfiable with respect to $\mathcal{T}$ and $\mathcal{R}$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source obtains undecidability for $\mathcal{SHN}^+$-concepts from that of the domino problem, by its reduction (Section 5, p. 252), and closes Section 5 by saying that the concept $A$ of its construction is satisfiable with respect to the axioms of the construction exactly when the grid has a compatible tiling (p. 253). The page states the undecidability of satisfiability with respect to a terminology and a role hierarchy, the form that sentence gives, with the names and the coding that [SHN⁺ satisfiability](shn-plus-satisfiability.md) adds.

The source's claims beyond the statement above. The same sentence adds that Lemma 2.3 internalises these axioms (p. 253). For a terminology $\mathcal{T}$, a role hierarchy $\mathcal{R}$ and $\mathcal{SHIF}$-concepts $C$ and $D$, Lemma 2.3 lets $C_{\mathcal{T}}$ be the conjunction of the concepts $\neg C_i \sqcup D_i$ over the axioms $C_i \sqsubseteq D_i$ of $\mathcal{T}$, takes a transitive role $U$ that occurs in none of $\mathcal{T}$, $C$, $D$ and $\mathcal{R}$, and extends $\mathcal{R}$ to $\mathcal{R}_U$ by the axioms $R \sqsubseteq U$ and $\mathsf{Inv}(R) \sqsubseteq U$ for every role $R$ that occurs in them; it states that satisfiability of $C$ with respect to $\mathcal{T}$ and $\mathcal{R}$ is equivalent to satisfiability of $C \sqcap C_{\mathcal{T}} \sqcap \forall U.C_{\mathcal{T}}$ with respect to $\mathcal{R}_U$ (p. 242). The abstract says that loosening the restrictions on which roles a number restriction may use makes every inference problem of this family of logics undecidable (p. 239).

## Depends on

- [Satisfiability of SHN⁺ concepts with respect to a terminology and a role hierarchy](shn-plus-satisfiability.md)
- [SHN⁺ and SHN concepts](shn-plus-concepts.md)
- [Role hierarchies and the sub-role relation of SHN](role-hierarchies.md)
- [Terminologies of SHN⁺ concepts](shn-plus-terminologies.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [The domino problem reduces to SHN⁺ satisfiability with respect to terminologies and role hierarchies](domino-problem-reduces-to-shn-plus-satisfiability.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- I. Horrocks, U. Sattler and S. Tobies, "Practical reasoning for very expressive description logics", *Logic Journal of the IGPL* 8(3):239–263, 2000, doi:[10.1093/jigpal/8.3.239](https://doi.org/10.1093/jigpal/8.3.239); read in the journal's typeset PDF as archived by the Internet Archive ([snapshot of July 2017](https://web.archive.org/web/20170706031542/http://jigpal.oxfordjournals.org/content/8/3/239.full.pdf)), whose page numbers are used: the abstract, p. 239, Lemma 2.3, p. 242, and Section 5, pp. 252–253.
