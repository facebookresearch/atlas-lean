# Rigid reachability is undecidable

Rigid reachability is undecidable already for single constraints over one fixed ground terminating rewrite system, with at most eight variables, each occurring at most three times, and with source and target sharing no variable.

**Theorem (Ganzinger, Jacquemard and Veanes).** [Rigid reachability](rigid-reachability-problems.md) is undecidable. Specifically, there are a finite signature and a fixed ground terminating system $R_u$ of rules over it such that no algorithm decides, given a ground term $t_{id}$ over a fixed finite signature $\Sigma_{id}$, whether the constraint $(R_u, s_{t_{id}}, t)$ below has a solution. These constraints have eight variables, each occurring at most three times, and their sources and targets share no variable.

Use the [fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md) for the construction. Its source and target use disjoint lists of variables. The source’s bound of eight belongs to this first-order family.

## Depends on

- [Fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- Lemma 1 of the source, due to Gurevich and Veanes: it is undecidable, given $t_{id}$, whether there are terms $s$ accepted by $A_{mv}$ and $t$ accepted by $A_{id}$ with $s \to^*_{\Pi_1} t$ and $t_{id} \bullet s \to^*_{\Pi_2} t$. Not yet a page.
- [Solving the labelled constraint is equivalent to shifted pairing](labelled-constraint-shifted-pairing.md)
- [The fixed labelled ground-rule system terminates](fixed-labelled-ground-system-terminates.md)

## Expansion

The remaining ingredient is the effective construction and correctness proof in Lemma 1. The fixed automaton $A_{\mathrm{mv}}$ must recognize encodings of machine-move sequences, and $A_{\mathrm{id}}$ must recognize encodings of configuration sequences. Prove that $\Pi_1$ checks equal lengths and that the $i$-th move starts at the $i$-th configuration. For a matched sequence of length $n\geq 1$, prove that $\Pi_2$ checks that $t_{\mathrm{id}}$ encodes the first configuration, that move $i$ leads to configuration $i+1$ for $1\leq i<n$, and that configuration $n$ is final. The construction must give an effective input encoding and establish that existence of the two witnesses is undecidable. Figure 1 explains the alignment; the full construction and proof are cited to Gurevich and Veanes. Lemmas 2 and 3 account for relabeling and subsystem separation, and Lemma 4 transfers the witness test to the single constraint. The fixed system's termination is separate. Constraint (1) gives the eight variables, the bound of three occurrences per variable, and the disjoint source and target variable lists; the remark after Theorem 1 makes no minimality claim.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 1, Section 2 (tree automata as ground rewrite systems), Section 3 with Lemma 1, Figure 1, Section 3.1 (renaming of constants, Lemma 2), Section 3.2 (the system $R_u$, constraint (1), Lemmas 3 and 4), Theorem 1 and the remark after it. Lemma 1 is cited there from Y. Gurevich and M. Veanes, "Partisan corroboration, and shifted pairing", Research Report MPI-I-98-2-014, Max-Planck-Institut für Informatik, 1998, which was not read.
