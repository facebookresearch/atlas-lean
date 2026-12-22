# SIDE-EFFECT-FREE DELETION PROPAGATION (project-join view) is NP-complete

The SIDE-EFFECT-FREE DELETION PROPAGATION (project-join view) decision problem lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a source database, that is, finite relations $R_1$ over $(A, B)$ and $R_2$ over $(B, C)$ with natural-number values, and a tuple $t$ of the view $V(R_1, R_2) = \Pi_{A,C}(R_1 \bowtie R_2)$. Question: is there a set of source tuples $T_1 \subseteq R_1$, $T_2 \subseteq R_2$ whose deletion is side-effect-free: it removes $t$ from the view and no other view tuple, that is, $V(R_1 \setminus T_1, R_2 \setminus T_2) = V(R_1, R_2) \setminus \{t\}$?

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈ R₂)` belongs to NP](side-effect-free-deletion-propagation-me.md), and [SAT reduces to SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈ R₂)`](sat-dec-poly-many-one-red-side-effect-fr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SIDE-EFFECT-FREE DELETION PROPAGATION (project-join view) decision problem](side-effect-free-deletion-propagation-de.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈ R₂)` belongs to NP](side-effect-free-deletion-propagation-me.md)
- [SAT reduces to SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈ R₂)`](sat-dec-poly-many-one-red-side-effect-fr.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Buneman, S. Khanna and W.-C. Tan, "On propagation of deletions and annotations through views", Proceedings of the 21st ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2002), 150-158, doi:10.1145/543613.543633 (Section 2.1.1, Theorem 2.1: deciding whether there is a side-effect-free deletion is NP-hard for the project-join query $\Pi_{A,C}(R_1(A, B) \bowtie R_2(B, C))$).
