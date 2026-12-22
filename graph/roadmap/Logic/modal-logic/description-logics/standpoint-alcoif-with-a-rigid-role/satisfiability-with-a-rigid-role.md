# Satisfiability of monodic standpoint ALCOIF TBoxes with one rigid role

The page assumes that the concept names are $A_0, A_1, \dots$, the role names $P_0, P_1, \dots$, the constants $o_0, o_1, \dots$ and the standpoint symbols other than $*$ are $s_0, s_1, \dots$, all pairwise distinct and one of each kind for each natural number: the signature of [first-order standpoint logic](first-order-standpoint-logic.md) is $\langle \mathbf P, \mathbf C, \mathbf S\rangle$ with $\mathbf P = \{A_0, A_1, \dots\} \cup \{P_0, P_1, \dots\}$, where the $A_i$ are unary and the $P_i$ binary, $\mathbf C = \{o_0, o_1, \dots\}$ and $\mathbf S = \{*, s_0, s_1, \dots\}$. The role name $E = P_0$ is the distinguished one. The page also assumes that the [TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md) over this signature are coded by natural numbers through a coding computable in both directions: the code of a TBox is computable from the TBox, and from a number one can compute whether it codes a TBox and, if it does, the TBox.

A TBox $\mathcal T$ is *satisfiable with $E$ rigid* if some [standpoint structure](standpoint-structures.md) $\mathfrak M$ for this signature in which $E$ is [rigid](rigid-predicates.md) is a [model](semantics-of-monodic-standpoint-alcoif.md) of $\mathcal T$. The *satisfiability problem for monodic standpoint ALCOIF TBoxes with one rigid role* is the set of codes of the TBoxes that are satisfiable with $E$ rigid.

## Remarks

The source's claims beyond the statement above. The source names the problem in its Theorem 29 as satisfiability of $\mathbb S^{\mathrm{mon}}_{\mathcal{ALCOIF}}$ TBoxes with one rigid binary predicate (p. 374), after describing the requirement that a single binary predicate $\mathtt E$, fixed in advance, be interpreted rigidly as perhaps the mildest way to lift monodicity (p. 374). It fixes no sets of names and no coding of TBoxes; the page adds them.

## Depends on

- [Formulae of first-order standpoint logic](first-order-standpoint-logic.md)
- [Concepts, functionality axioms and TBoxes of monodic standpoint ALCOIF](monodic-standpoint-alcoif.md)
- [Standpoint structures](standpoint-structures.md)
- [Rigid predicates of a standpoint structure](rigid-predicates.md)
- [Satisfaction of monodic standpoint ALCOIF TBoxes](semantics-of-monodic-standpoint-alcoif.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 5.2 and Theorem 29, p. 374.
