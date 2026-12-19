# Step soundness of DRAT addition and deletion certificates

In every valid DRAT proof sequence $F_0, F_1, \dots, F_m$, each RUP addition preserves logical equivalence, each RAT addition preserves equisatisfiability, and each clause deletion preserves satisfiability, so deriving the empty clause $\bot \in F_m$ certifies that $F_0$ is unsatisfiable.

Let $F_0$ be a finite CNF formula and let $I_1, \dots, I_m$ be a DRAT certificate defining accumulated clause sets $F_0, F_1, \dots, F_m$, where each step $I_t$ is either:

- an addition $\langle a, C_t \rangle$ setting $F_t = F_{t-1} \cup \{C_t\}$ such that $C_t$ is RUP or RAT with respect to $F_{t-1}$; or
- a deletion $\langle d, C_t \rangle$ setting $F_t = F_{t-1} \setminus \{C_t\}$ for an arbitrary clause $C_t$.

**Theorem (Wetzler–Heule–Hunt).**

1. *Single-step preservation of satisfiability:* For every $t \in \{1, \dots, m\}$, if $F_{t-1}$ is satisfiable, then $F_t$ is satisfiable:
   - if $I_t = \langle a, C_t \rangle$ is RUP, then every model of $F_{t-1}$ satisfies $F_t$;
   - if $I_t = \langle a, C_t \rangle$ is RAT on pivot $\ell \in C_t$, then either a model $\alpha$ of $F_{t-1}$ already satisfies $C_t$, or flipping $\ell$ produces a model $\alpha'$ of $F_t$;
   - if $I_t = \langle d, C_t \rangle$ is a deletion, then $F_t \subseteq F_{t-1}$, so every model of $F_{t-1}$ automatically satisfies $F_t$.
2. *Global soundness:* If $\bot \in F_m$, then $F_0$ is unsatisfiable (and every step can be checked in time polynomial in $|F_0| + |I_1| + \dots + |I_m|$, making DRAT a Cook–Reckhow propositional proof system).

Note that clause deletion preserves satisfiability in the forward direction ($F_{t-1}$ SAT $\implies F_t$ SAT) while potentially weakening the formula (it may turn an unsatisfiable formula satisfiable, which is harmless for soundness since no valid DRAT continuation from a satisfiable $F_t$ can derive $\bot$); crucially, deleting clauses can make later RAT checks succeed more easily by removing clauses containing $\bar{\ell}$.

**Proof.** Induction on $t$ from $0$ to $m$ using RUP soundness, the RAT literal-flip lemma, and subset monotonicity of clause satisfaction gives ($F_0$ SAT $\implies F_m$ SAT). Since no assignment satisfies $\bot \in F_m$, $F_m$ is unsatisfiable, hence $F_0$ is unsatisfiable.

## Depends on

- [DRAT proofs](../../../../propositional-logic/sat-solving/drat-proofs.md)
- [DRAT, PR and related clausal proof systems](../clausal-redundancy-proof-systems/drat-and-pr-proof-systems.md)
- [Soundness of Reverse Unit Propagation (RUP) clause addition](rup-soundness-via-unit-propagation.md)
- [Adding a RAT clause preserves satisfiability](../../../../propositional-logic/sat-solving/adding-a-rat-clause-preserves-satisfiability.md)

## Proof depends on

- [Soundness of Reverse Unit Propagation (RUP) clause addition](rup-soundness-via-unit-propagation.md)
- [Adding a RAT clause preserves satisfiability](../../../../propositional-logic/sat-solving/adding-a-rat-clause-preserves-satisfiability.md)

## Sources

- N. Wetzler, M. J. H. Heule, and W. A. Hunt Jr., "DRAT-trim: efficient checking and trimming using expressive clausal proofs", in *SAT 2014*, LNCS 8561, Springer, 2014, pp. 422–429, [doi:10.1007/978-3-319-09284-3_31](https://doi.org/10.1007/978-3-319-09284-3_31) (Sections 2 and 3: soundness of DRAT additions and deletions).
- M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, and N. Wetzler, "Efficient, verified checking of propositional proofs", in *ITP 2017*, LNCS 10499, Springer, 2017, pp. 269–284, [doi:10.1007/978-3-319-66107-0_18](https://doi.org/10.1007/978-3-319-66107-0_18) (Section 2: formal soundness of DRAT).
