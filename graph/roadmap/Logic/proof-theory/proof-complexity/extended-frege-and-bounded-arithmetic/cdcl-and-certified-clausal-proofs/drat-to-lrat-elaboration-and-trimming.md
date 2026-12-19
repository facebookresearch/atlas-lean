# Backward trimming and DRAT-to-LRAT proof elaboration

Every valid DRAT refutation of an unsatisfiable CNF formula can be trimmed by backward dependency marking and elaborated in polynomial time into an accepted, hint-annotated LRAT refutation of the same formula.

Let $F_0$ be a finite CNF formula and let $\Pi = (I_1, \dots, I_m)$ be a valid DRAT refutation of $F_0$ ending with $\langle a, \bot \rangle$.

**Theorem (Wetzler–Heule–Hunt; Cruz-Filipe–Heule–Hunt–Kaufmann–Schneider-Kamp).**

1. *Backward trimming:* Marking the final empty clause $\bot$ as core and processing additions backwards from $t = m$ down to $1$ (checking RUP/RAT only for marked clauses and marking every antecedent clause actually participating in the unit-propagation conflict analysis) yields a subsequence $\Pi' \subseteq \Pi$ that remains a valid DRAT refutation of $F_0$ and identifies an unsatisfiable core $F_{\mathrm{core}} \subseteq F_0$.
2. *Polynomial-time elaboration to LRAT:* Recording the exact ordered list of clause identifiers used by unit propagation during each marked RUP check (and for each non-tautological resolvent in each marked RAT check) elaborates $\Pi$ in time polynomial in $|F_0| + |\Pi|$ into a valid LRAT refutation $\Pi_{\mathrm{LRAT}}$ accepted by the hint-guided LRAT checker.

**Proof sketch.** Forward validation of $\Pi$ records the active clause set $F_{t-1}$ at each step $t$. During the backward pass, whenever a marked clause $C_t$ is verified as RUP on $F_{t-1}$ by unit propagation on $F_{t-1} \cup \overline{C_t}$, tracing the conflict graph backwards from the falsified clause yields an ordered list of active clause IDs that force each unit literal and reach conflict in a single pass; all unmarked clauses are omitted from $\Pi_{\mathrm{LRAT}}$ without breaking any hint dependency, and RAT steps are elaborated identically by recording the negative ID of every active resolution partner together with its positive RUP hint list.

## Depends on

- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)
- [Linear-time soundness of hint-guided LRAT verification](lrat-linear-time-verification-soundness.md)
- [Every unsatisfiable CNF has an LRAT refutation](../../../../propositional-logic/proof-certificates/every-unsatisfiable-cnf-has-an-lrat-refutation.md)

## Proof depends on

- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)
- [Linear-time soundness of hint-guided LRAT verification](lrat-linear-time-verification-soundness.md)

## Sources

- N. Wetzler, M. J. H. Heule, and W. A. Hunt Jr., "DRAT-trim: efficient checking and trimming using expressive clausal proofs", in *SAT 2014*, LNCS 8561, Springer, 2014, pp. 422–429, [doi:10.1007/978-3-319-09284-3_31](https://doi.org/10.1007/978-3-319-09284-3_31) (Section 4: backward checking and core trimming).
- L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, and P. Schneider-Kamp, "Efficient certified RAT verification", in *CADE-26*, LNCS 10395, Springer, 2017, pp. 220–236, [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14) (Sections 3 and 5: DRAT-to-LRAT hint elaboration).
