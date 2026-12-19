# Monodic standpoint ALCOIF with a rigid role

Standpoint logic adds to first-order logic modal operators $\lozenge_e$ and $\square_e$ read relative to a standpoint $e$, interpreted in standpoint structures, which give one first-order structure over a common domain for each precisification. In monodic standpoint extensions of description logics, the modal operators apply to concepts and axioms. Gómez Álvarez and Rudolph state that satisfiability in the monodic standpoint extensions of the description logics $\mathcal{ALCOIQB}^{\mathsf{Self}}$, $\mathcal{SHOIQB}_s$ and $\mathcal{SROIQB}_s$ has the complexity of the underlying description logic: NExpTime-complete for the first two and N2ExpTime-complete for the third (their Theorems 26 and 27). Their Theorem 29 states that requiring one role name $E$ to be interpreted identically in all precisifications, which the first-order standpoint formula $\forall x.\forall y.(E(x, y) \to \square_* E(x, y))$ expresses but which is not monodic, makes TBox satisfiability undecidable already for monodic standpoint ALCOIF with one nominal and one functionality axiom; their argument reduces a tiling problem with initial conditions for a fixed tiling system. They contrast this with the result of Artale, Lutz and Toman that satisfiability of ALCIQ TBoxes with arbitrarily many rigid roles and one S5 modality in front of concepts and roles is decidable in 2ExpTime.

- [Formulae of first-order standpoint logic](first-order-standpoint-logic.md)
- [Standpoint structures](standpoint-structures.md)
- [Rigid predicates of a standpoint structure](rigid-predicates.md)
- [Satisfaction of first-order standpoint formulae](satisfaction-in-standpoint-structures.md)
- [Concepts, functionality axioms and TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md)
- [Satisfaction of monodic standpoint ALCOIF TBoxes](semantics-of-monodic-standpoint-alcoif.md)
- [Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role](satisfiability-with-a-rigid-role.md)
- [Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role is undecidable](satisfiability-with-a-rigid-role-is-undecidable.md)
- [Tiling systems and tilings with an initial condition](tilings-with-an-initial-condition.md)
- [The rigid-role pointer TBox](rigid-role-pointer-tbox.md)
- [Oppositely marked two-step paths have the same endpoint](rigid-role-pointer-paths-have-the-same-endpoint.md)

## Sources

L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 2.1, first-order standpoint logic, standpoint structures and rigid predicates, p. 367; Section 4, Theorems 26 and 27, pp. 372–373; Section 5, the tiling problems, p. 373, and Section 5.2, Theorem 29 and the comparison with Artale, Lutz and Toman, p. 374. The extended version, "(Extended Version with Appendix)", [arXiv:2508.00653v1](https://arxiv.org/abs/2508.00653v1), has the same numbering.
