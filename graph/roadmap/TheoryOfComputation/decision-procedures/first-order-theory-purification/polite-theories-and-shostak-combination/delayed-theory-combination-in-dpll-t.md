# Delayed Theory Combination in DPLL(T)

Delayed Theory Combination (DTC) integrates Nelson–Oppen combination into $\mathrm{DPLL}(T)$ by delegating branching over interface equalities $e_{ij} = (v_i = v_j)$ to the SAT engine without requiring interface-equality deduction completeness from the individual theory solvers.

Let $T_1$ and $T_2$ be signature-disjoint stably-infinite theories with sound, complete, terminating, incremental, and backtrackable quantifier-free literal-conjunction solvers, and let $\varphi$ be a purified quantifier-free $(\Sigma_1 \cup \Sigma_2)$-formula with finite set of interface variables $V = \{v_1, \dots, v_m\}$ and interface equalities $E_V := \{e_{ij} := (v_i = v_j) : 1 \le i < j \le m\}$.

**Theorem (Bozzano et al.; Bruttomesso et al.).** Consider the Delayed Theory Combination (DTC) procedure operating on the propositional abstraction of $\varphi$ augmented with Boolean variables for the interface equalities $E_V$, where the SAT solver enumerates assignments over both original atoms and $E_V$, each $T_i$-solver checks consistency of its $i$-pure subassignment together with the currently assigned interface literals from $E_V$ and returns conflict sets when inconsistent, and SAT is returned only when a total assignment satisfies $\varphi$ and assigns all $E_V$ consistently with both $T_1$ and $T_2$.

1. *Soundness, termination, and completeness (Bozzano et al. 2006):* DTC terminates on every input $\varphi$ and returns SAT if and only if $\varphi$ is $(T_1 \cup T_2)$-satisfiable, for both convex and non-convex theories without requiring $e_{ij}$-deduction completeness of the $T_i$-solvers.
2. *Comparative search-space bound (Bruttomesso et al. 2006, Sections 4–5, Theorems 1–2; 2009, Section 5):* Under Strategy 1 with conflict-driven learning and backjumping, when the $T_i$-solvers are $e_{ij}$-deduction complete, DTC emulates Nelson–Oppen with no extra Boolean branches on interface equalities (Theorem 1); when the $T_i$-solvers are $\neg e_{ij}$-minimal (without requiring $e_{ij}$-deduction completeness), the total number of DTC branches and deductions on each propositional assignment is bounded by the corresponding Nelson–Oppen branches and deductions ($\mathrm{dtc\_br} + \mathrm{dtc\_ded} \le \mathrm{no\_br} + \mathrm{no\_ded}$, Theorem 2).

## Depends on

- [DPLL modulo theories transition system](../../satisfiability-modulo-theories/dpll-modulo-theories-transition-system.md)
- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Theory solvers for DPLL(T)](../../satisfiability-modulo-theories/theory-solvers-for-dpll-t.md)

## Proof depends on

- [Final states of DPLL modulo theories](../../satisfiability-modulo-theories/final-states-of-dpll-modulo-theories.md)
- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Purification into separate form](../../satisfiability-modulo-theories/purification-into-separate-form.md)

## Sources

- M. Bozzano, R. Bruttomesso, A. Cimatti, T. Junttila, S. Ranise, P. van Rossum, and R. Sebastiani, "Efficient theory combination via Boolean search", *Information and Computation* 204(10):1493–1525, 2006, [doi:10.1016/j.ic.2005.05.011](https://doi.org/10.1016/j.ic.2005.05.011) (Sections 3–5: Delayed Theory Combination soundness, completeness, and termination).
- R. Bruttomesso, A. Cimatti, A. Franzén, A. Griggio, and R. Sebastiani, "Delayed theory combination vs. Nelson–Oppen for satisfiability modulo theories: a comparative analysis", in *LPAR 2006*, LNCS 4246, Springer, 2006, pp. 527–541, author's copy [https://es-static.fbk.eu/people/griggio/papers/lpar06_dtc.pdf](https://es-static.fbk.eu/people/griggio/papers/lpar06_dtc.pdf) (Sections 4–5, Theorems 1 and 2: comparative emulation bounds for $e_{ij}$-deduction-complete and $\neg e_{ij}$-minimal solvers under Strategy 1), journal version *Annals of Mathematics and Artificial Intelligence* 55(1–2):63–99, 2009, [doi:10.1007/s10472-009-9152-7](https://doi.org/10.1007/s10472-009-9152-7) (Section 5: DTC procedure).
