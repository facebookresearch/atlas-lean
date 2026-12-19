# Self-involuting constants can be eliminated from trace equations

Before constructing the conference automaton, a constrained trace equation may be normalized so that no input constant is self-involuting; a fresh marker is then the only self-involuting constant.

Let $(U,V,\mu)$ be a [trace equation with recognizable constraints](trace-equations-with-constraints.md) over the resource monoid $M(A,\rho)$ with involution. The conference construction invokes a standard technique, citing Diekert and Muscholl, to assume that no constant of the initial equation is self-involuting. It then adjoins a fresh constant $\#$ such that $\bar\#=\#$ and $\rho(\#)=\mathcal R$, while

$$
\emptyset \ne \rho(a) \subsetneq \mathcal R
$$

for every other constant $a$.

## Depends on

- [Trace equations with recognizable constraints](trace-equations-with-constraints.md)

## Proof depends on

None.

## Expansion

The unrefereed detailed proof in arXiv:1603.02966v1, Appendix A.2--A.4, gives a stronger solution-set construction: it splits self-involuting constants into inverse copies and decodes reduced solutions with a morphism that erases the inverse copies. That decoder does not respect the involution. The conference paper settles only the normalization stated above, and Diekert--Muscholl settles solvability rather than preservation of an endomorphism description of every solution. This page remains not ready until a settling source supports the stronger solution-set reduction, or a formalization avoids it as the journal construction does.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 3 ("Basic concepts"), first two paragraphs
- Volker Diekert, Anca Muscholl, "Solvability of Equations in Graph Groups Is Decidable", International Journal of Algebra and Computation 16(6), 1047--1070 (2006), https://doi.org/10.1142/S0218196706003372; the standard elimination technique cited by the ICALP paper
- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", arXiv:1603.02966v1, https://arxiv.org/abs/1603.02966v1, Appendix A.2--A.4, especially Lemma 12, for the unrefereed proof detail described in the expansion
