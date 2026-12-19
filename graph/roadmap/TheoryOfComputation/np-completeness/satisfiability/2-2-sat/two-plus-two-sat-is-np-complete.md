# 2+2-SAT is NP-complete

The [2+2-SAT](two-plus-two-sat.md) problem is [NP-complete](../../../complexity-classes/mahaney-s-theorem/npcomplete.md): it belongs to [NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md), and every decision problem in NP reduces to it by a [polynomial-time many-one reduction](../../cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md).

## Depends on

- [The 2+2-SAT problem](two-plus-two-sat.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [The 3SAT decision problem](../3-satisfiability/sat3-dec.md)
- [3SAT is NP-complete](../3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Expansion

None of the read sources proves the theorem: Lutz and Wolter (2017, Section 3.2, p. 16) and Krisnadhi (2007, Section 3.1, Theorem 3.2, p. 17) credit the NP-completeness of 2+2-SAT to Schaerf (1993) (not read; unverified), Donini (draft chapter PDF, Section 3.7, p. 136) states coNP-completeness of the complement citing Schaerf (1994, Theorem 4.2.6) (not read; unverified), and Calvanese, De Giacomo, Lembo, Lenzerini and Rosati (author manuscript, Section 4.3, p. 38) state coNP-completeness of 2+2-CNF unsatisfiability citing Donini, Lenzerini, Nardi and Schaerf (1994) (not read; unverified). Krisnadhi (p. 17) and Donini (p. 136) describe the reduction from 3-SAT only in outline (padding mixed 3-literal clauses with a fourth constantly false disjunct and replacing unmixed 3-literal clauses with two 2+2 clauses using a new variable, with Donini illustrating $X \vee Y \vee \neg Z$ rewritten as $X \vee Y \vee \neg Z \vee \neg\mathbf{true}$), without giving the explicit replacement clauses or proving membership in NP. A good expansion verifies and cites a source that proves the NP-completeness of 2+2-SAT at its printed locator.

## Sources

- A. A. Krisnadhi, *Data Complexity of Instance Checking in The $\mathcal{EL}$ Family of Description Logics*, Master's Thesis, Technische Universität Dresden, March 9, 2007 (<https://lat.inf.tu-dresden.de/research/theses/2007/Kri-Mas-07.pdf>): Section 3.1, p. 17 (Theorem 3.2 and the preceding paragraph describing the reduction from 3-SAT in outline, citing Schaerf 1993 (not read; unverified)).
- F. M. Donini, "Complexity of Reasoning", Chapter 3 in F. Baader, D. Calvanese, D. L. McGuinness, D. Nardi and P. F. Patel-Schneider (eds.), *The Description Logic Handbook: Theory, Implementation, and Applications*, Cambridge University Press, 2003 (not read; unverified); read in the draft chapter PDF hosted at <https://www.inf.unibz.it/~franconi/dl/course/dlhb/dlhb-03.pdf> (numbered pp. 101–141): Section 3.7, p. 136 (the paragraph following Definition 3.40, outlining the reduction from 3-SAT and stating coNP-completeness of the complement, citing Schaerf 1994, Theorem 4.2.6 (not read; unverified)).
- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 3.2, p. 16 (NP-completeness of 2+2-SAT, citing Schaerf 1993 (not read; unverified)).
- D. Calvanese, G. De Giacomo, D. Lembo, M. Lenzerini and R. Rosati, "Data complexity of query answering in description logics", *Artificial Intelligence* 195, pp. 335–360, 2013, doi:10.1016/j.artint.2012.10.003 (not read; unverified); read in the authors' manuscript hosted at <http://www.diag.uniroma1.it/~lembo/papers/calv-etal-AIJ-2012.pdf> (48 pp.): Section 4.3, p. 38 (coNP-completeness of 2+2-CNF unsatisfiability, citing Donini, Lenzerini, Nardi and Schaerf 1994 (not read; unverified)).
- A. Schaerf, "On the complexity of the instance checking problem in concept languages with existential quantification", *Journal of Intelligent Information Systems* 2(3), pp. 265–278, 1993, doi:10.1007/BF00962071 (not read; unverified), credited in Krisnadhi (2007), p. 17, and Lutz and Wolter (2017), p. 16, for the NP-completeness of 2+2-SAT.
- A. Schaerf, *Query Answering in Concept-Based Knowledge Representation Systems: Algorithms, Complexity, and Semantic Issues*, Ph.D. thesis, Dipartimento di Informatica e Sistemistica, Università di Roma "La Sapienza", 1994 (not read; unverified), credited in Donini (draft chapter PDF, p. 136) as Theorem 4.2.6.
- F. M. Donini, M. Lenzerini, D. Nardi and A. Schaerf, "Deduction in concept languages: From subsumption to instance checking", *Journal of Logic and Computation* 4(4), pp. 423–452, 1994, doi:10.1093/logcom/4.4.423 (not read; unverified), credited in Calvanese, De Giacomo, Lembo, Lenzerini and Rosati (author manuscript, p. 38) for coNP-completeness of 2+2-CNF unsatisfiability.
