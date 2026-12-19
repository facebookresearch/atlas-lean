# Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role is undecidable

Satisfiability of monodic standpoint ALCOIF TBoxes in which one distinguished role name must be interpreted identically in all precisifications is undecidable, even for TBoxes with one constant and one functionality axiom.

**Theorem (Gómez Álvarez and Rudolph).** With the names, the distinguished role name $E$ and the coding of the [satisfiability problem for monodic standpoint ALCOIF TBoxes with one rigid role](satisfiability-with-a-rigid-role.md), the set of codes of the [TBoxes](monodic-standpoint-alcoif.md) that are satisfiable with $E$ rigid is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Nor is the set of codes of the TBoxes that are satisfiable with $E$ rigid and in which exactly one constant and exactly one functionality axiom occur.

## Remarks

The source's claims beyond the statement above. The source presents its Theorem 29 as showing, by reducing the undecidable one of the two tiling problems it recalls, that a single rigid binary predicate already makes a sublogic of $\mathbb S^{\mathrm{mon}}_{\mathcal{SHOIQB}_s}$ undecidable (p. 374). The page reads the undecidability in Theorem 29 as undecidability by multi-stack machines, and the theorem's restriction to a single nominal and a single functionality statement as exactly one constant, which may occur in several nominals, and exactly one functionality axiom.

## Depends on

- [Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role](satisfiability-with-a-rigid-role.md)
- [Concepts, functionality axioms and TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Oppositely marked two-step paths have the same endpoint](rigid-role-pointer-paths-have-the-same-endpoint.md)

## Expansion

The [rigid-role pointer TBox](rigid-role-pointer-tbox.md) and its [common-endpoint lemma](rigid-role-pointer-paths-have-the-same-endpoint.md) record the axioms and local argument after Theorem 29 (§5.2, p. 374). Two prerequisites remain. First, specify an effective coding of finite initial conditions by natural numbers and prove that, for some fixed [tiling system](tilings-with-an-initial-condition.md), the codes of conditions that extend to a tiling of $\mathbb N\times\mathbb N$ are not decidable by a multi-stack machine. Gómez Álvarez and Rudolph state the fixed-system result without proof (§5, p. 373); van Emde Boas's origin-constrained quadrant result instead allows the tile set to vary (§3, preprint p. 10). Second, give the full computable construction of a TBox with exactly one constant and exactly one functionality axiom, and prove that it is satisfiable with $E$ rigid if and only if the given initial condition extends to a tiling for that fixed system.

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 5, the tiling problems, p. 373, and Section 5.2, Theorem 29 and the argument after it, p. 374. The extended version, "(Extended Version with Appendix)", arXiv:2508.00653v1, <https://arxiv.org/abs/2508.00653v1>, has the same numbering and gives the same argument for Theorem 29.
- P. van Emde Boas, "The convenience of tilings", in A. Sorbi (ed.), *Complexity, Logic, and Recursion Theory*, Lecture Notes in Pure and Applied Mathematics 187, Marcel Dekker, 1997, pp. 331–363, doi:10.1201/9780429187490-12; read in a [preprint dated 15 July 1996](https://www.inf.unibz.it/~calvanese/teaching/13-14-tc/lecture-notes/emde-boas-tiling-1997.pdf): Section 3, "The master reduction", pp. 7–11.
