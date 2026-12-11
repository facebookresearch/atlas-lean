# CDCL runs emit linear-length RUP and DRAT certificates

Every conflict clause learned by CDCL conflict analysis is a RUP clause with respect to the current clause database, so logging each learned clause and clause deletion yields a valid DRAT refutation whose step count equals the number of conflicts plus deletions.

Let $F$ be an unsatisfiable CNF formula and consider a CDCL refutation run performing $m$ conflict-learning steps (under 1-UIP or any resolution-based conflict-cut learning scheme that derives each learned clause $C_j$ by trivial resolution over propagation antecedents) and $d$ clause deletions, ending at a level-$0$ conflict.

**Theorem (Goldberg–Novikov; Van Gelder; Wetzler–Heule–Hunt).**

1. Each learned conflict clause $C_j$ ($1 \le j \le m$) satisfies the RUP property $F_{j-1} \vdash_1 C_j$ with respect to the active clause database $F_{j-1}$ immediately preceding its addition.
2. Appending $\langle a, C_j \rangle$ at each conflict, $\langle d, D \rangle$ at each clause deletion, and $\langle a, \bot \rangle$ upon the final level-$0$ conflict produces a valid RUP/DRAT refutation of $F$ with exactly $m + 1$ additions and $d$ deletions.

**Proof sketch.** Suppose $C_j$ is derived from a falsified conflict clause $C_{\mathrm{conf}} \in F_{j-1}$ by resolving backwards along a sequence of antecedent clauses $A_1, \dots, A_r \in F_{j-1}$ on propagated literals $\ell_1, \dots, \ell_r$ in reverse trail order. Starting from $F_{j-1} \cup \overline{C_j}$, all literals of $A_r$ except $\ell_r$ lie in $C_j$ (so are falsified by $\overline{C_j}$), forcing unit propagation of $\ell_r$; inductively, every $\ell_r, \ell_{r-1}, \dots, \ell_1$ is unit-propagated in forward order until $C_{\mathrm{conf}}$ becomes falsified, yielding conflict. Thus every learned clause is RUP, and the final level-$0$ conflict witnesses $F_m \vdash_1 \bot$.

## Depends on

- [1-UIP conflict analysis yields an asserting, RUP, trivial-resolution clause](first-uip-clause-is-asserting-and-derivable.md)
- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)

## Proof depends on

- [1-UIP conflict analysis yields an asserting, RUP, trivial-resolution clause](first-uip-clause-is-asserting-and-derivable.md)
- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)

## Sources

- E. Goldberg and Y. Novikov, "Verification of proofs of unsatisfiability for CNF formulas", in *DATE 2003*, IEEE, 2003, pp. 886–891, [doi:10.1109/DATE.2003.1253718](https://doi.org/10.1109/DATE.2003.1253718) (Section 2–3: RUP logging for CDCL solvers).
- A. Van Gelder, "Verifying RUP proofs of propositional unsatisfiability", in *ISAIM 2008*, 2008 (formal analysis of RUP proof logging from conflict-driven solvers).
- N. Wetzler, M. J. H. Heule, and W. A. Hunt Jr., "DRAT-trim: efficient checking and trimming using expressive clausal proofs", in *SAT 2014*, LNCS 8561, Springer, 2014, pp. 422–429, [doi:10.1007/978-3-319-09284-3_31](https://doi.org/10.1007/978-3-319-09284-3_31) (Section 3: CDCL and inprocessing logging in DRAT).
