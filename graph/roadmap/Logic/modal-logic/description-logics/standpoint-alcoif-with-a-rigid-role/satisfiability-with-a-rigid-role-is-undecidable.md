# Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role is undecidable

Satisfiability of monodic standpoint ALCOIF TBoxes in which one distinguished role name must be interpreted identically in all precisifications is undecidable, even for TBoxes with one constant and one functionality axiom.

**Theorem (Gómez Álvarez and Rudolph).** With the names, the distinguished role name $E$ and the coding of the [satisfiability problem for monodic standpoint ALCOIF TBoxes with one rigid role](satisfiability-with-a-rigid-role.md), the set of codes of the [TBoxes](monodic-standpoint-alcoif.md) that are satisfiable with $E$ rigid is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md). Nor is the set of codes of the TBoxes that are satisfiable with $E$ rigid and in which exactly one constant and exactly one functionality axiom occur.

## Remarks

The source's claims beyond the statement above. The source presents its Theorem 29 as showing, by reducing the undecidable one of the two tiling problems it recalls, that a single rigid binary predicate already makes a sublogic of $\mathbb S^{\mathrm{mon}}_{\mathcal{SHOIQB}_s}$ undecidable (p. 374). The page reads the undecidability in Theorem 29 as undecidability by multi-stack machines, and the theorem's restriction to a single nominal and a single functionality statement as exactly one constant, which may occur in several nominals, and exactly one functionality axiom.

## Depends on

- [Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role](satisfiability-with-a-rigid-role.md)
- [Concepts, functionality axioms and TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source proves the theorem by reducing to it the second tiling problem it recalls, which it states without proof or reference: for a fixed [tiling system](tilings-with-an-initial-condition.md) $\mathbb T_{\mathrm{und}}$, whether a given initial condition has a $\mathbb T_{\mathrm{und}}$-tiling of $\mathbb N \times \mathbb N$. This page becomes ready once pages state, from settled sources:

- that some tiling system $\mathbb T_{\mathrm{und}}$ makes this problem, with initial conditions coded by natural numbers, undecidable (proof prerequisite; not yet stated). P. van Emde Boas, "The convenience of tilings" (1997), Section 3, encodes the computation of a machine $M$ on a blank tape in a tile set determined by $M$ alone, and so sketches why the origin-constrained quadrant tiling problem, whose input includes the tile set, is undecidable (read in a preprint dated 15 July 1996, p. 10). With a universal machine, whose halting problem is undecidable by [Halting is undecidable](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md), such an encoding would fix the tiling system. The [undecidability of the tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md) for the plane, whose input is the tile set and which has no initial condition, does not give it. Nor does [Undecidability of tiling the quadrant with an origin constraint, as a statement](../../../../TheoryOfComputation/np-completeness/satisfiability/promise-and-quantified-csp/blp-and-aip-solvability/seeded-quadrant-tiling.md), whose tile set, with the tiles allowed at the origin, is part of the input.
- that a computable map sends each initial condition to a TBox in which exactly one constant and exactly one functionality axiom occur, and which is satisfiable with $E$ rigid if and only if the initial condition has a $\mathbb T_{\mathrm{und}}$-tiling of $\mathbb N \times \mathbb N$ (proof prerequisite; not yet stated). The source prints three GCIs and the functionality axiom $\mathit{func}(\mathtt{Point})$, meant to enforce an $\mathbb N \times \mathbb N$ grid in which $E$ represents both horizontal and vertical edges, told apart by rigid markers for even and odd rows, and states that a $\mathbb T_{\mathrm{und}}$-tiling on top is obtained much as in the previous case, its reduction for $\mathbb T_{\mathrm{exp}}$ in Section 5.1 (p. 374). It prints neither the whole TBox nor a proof that the reduction is correct, and its extended version, arXiv:2508.00653v1, prints the same argument.

The two pages under `## Proof depends on` then give both clauses of the theorem.

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 5, the tiling problems, p. 373, and Section 5.2, Theorem 29 and the argument after it, p. 374. The extended version, "(Extended Version with Appendix)", arXiv:2508.00653v1, <https://arxiv.org/abs/2508.00653v1>, has the same numbering and gives the same argument for Theorem 29.
- P. van Emde Boas, "The convenience of tilings", in A. Sorbi (ed.), *Complexity, Logic, and Recursion Theory*, Lecture Notes in Pure and Applied Mathematics 187, Marcel Dekker, 1997, pp. 331–363, doi:10.1201/9780429187490-12; read in a [preprint dated 15 July 1996](https://www.inf.unibz.it/~calvanese/teaching/13-14-tc/lecture-notes/emde-boas-tiling-1997.pdf): Section 3, "The master reduction", pp. 7–11.
