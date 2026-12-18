# Rigid reachability is undecidable

Rigid reachability is undecidable already for single constraints over one fixed ground terminating rewrite system, with at most eight variables, each occurring at most three times, and with source and target sharing no variable.

**Theorem (Ganzinger, Jacquemard and Veanes).** [Rigid reachability](rigid-reachability-problems.md) is undecidable. Specifically, there are a finite signature and a fixed ground terminating system $R_u$ of rules over it such that no algorithm decides, given a ground term $t_{id}$ over a fixed finite signature $\Sigma_{id}$, whether the constraint $(R_u, s_{t_{id}}, t)$ below has a solution. These constraints have eight variables, each occurring at most three times, and their sources and targets share no variable.

Use the [fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md) for the construction. Its source and target use disjoint lists of variables. The source’s bound of eight belongs to this first-order family.

## Depends on

- [Fixed labelled ground-rule family](labelled-ground-rule-family-for-rigid-reachability.md)
- [Rigid reachability problems](rigid-reachability-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Lemma 1 of the source, due to Gurevich and Veanes: it is undecidable, given $t_{id}$, whether there are terms $s$ accepted by $A_{mv}$ and $t$ accepted by $A_{id}$ with $s \to^*_{\Pi_1} t$ and $t_{id} \bullet s \to^*_{\Pi_2} t$. Not yet a page.

## Expansion

Lemma 1 encodes the acceptance problem of a Turing machine by *shifted pairing*: a term accepted by $A_{mv}$ lists moves of the machine, a term accepted by $A_{id}$ lists configurations, $\Pi_1$ checks that the $i$-th move starts from the $i$-th configuration, and $\Pi_2$ checks that $t_{id}$ represents the first configuration, that the $i$-th move leads to the $(i+1)$-st configuration, and that the last configuration is final. The source combines the four systems into the single system $R_u$ and keeps their rules from interfering by renaming constants (Lemma 2). A solution of the constraint then splits into solutions of twelve constraints, one for each argument position of $f_u$, each with its own subsystem of $R_u$ (Lemma 3), and the constraint is solvable exactly when the condition of Lemma 1 holds for $t_{id}$ (Lemma 4). Theorem 1 follows from Lemmas 1 and 4. $R_u$ is terminating by inspection of its subsystems, and the bounds on variables are properties of the constraints. The authors note that they did not try to minimize the number of variables.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 1, Section 2 (tree automata as ground rewrite systems), Section 3 with Lemma 1, Figure 1, Section 3.1 (renaming of constants, Lemma 2), Section 3.2 (the system $R_u$, constraint (1), Lemmas 3 and 4), Theorem 1 and the remark after it. Lemma 1 is cited there from Y. Gurevich and M. Veanes, "Partisan corroboration, and shifted pairing", Research Report MPI-I-98-2-014, Max-Planck-Institut für Informatik, 1998, which was not read.
