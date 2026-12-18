# Delayed Theory Combination in DPLL(T)

Delayed Theory Combination (DTC) integrates Nelson–Oppen combination into $\mathrm{DPLL}(T)$ by delegating branching over interface equalities $e_{ij} = (v_i = v_j)$ to the SAT engine, emulating Nelson–Oppen with bounded Boolean search under Strategy 1 for both $e_{ij}$-deduction-complete and $\neg e_{ij}$-minimal solvers.

Let $T_1$ and $T_2$ be signature-disjoint stably-infinite (possibly non-convex) theories with incremental, backtrackable quantifier-free literal-conjunction solvers, and let $\varphi$ be a purified quantifier-free $(\Sigma_1 \cup \Sigma_2)$-formula with finite set of interface variables $V = \{v_1, \dots, v_m\}$ and interface equalities $E_V := \{e_{ij} := (v_i = v_j) : 1 \le i < j \le m\}$. Following Bruttomesso et al. (2006, Sections 2.1 and 3):

- An *$e_{ij}$-deduction* by the $T_i$-solver on a branch $\mu$ is an entailment $\mu^* \models_{T_i} \bigvee_{j=1}^k e_j$, where $\mu^* \subseteq \mu_{T_i}$ is a subset of $i$-pure literals in $\mu$ and each $e_j \in E_V$ is an unassigned interface equality on variables in $\mu$. A $T_i$-solver is *$e_{ij}$-deduction complete* if it infers all such (disjunctions of) interface equalities required by Nelson–Oppen.
- A theory conflict set $\eta$ returned by a $T_i$-solver is *$\neg e_{ij}$-minimal* if $\eta \setminus \{\neg e_{ij}\}$ is not $T_i$-inconsistent for every $\neg e_{ij} \in \eta$; the $T_i$-solver is *$\neg e_{ij}$-minimal* if every conflict set it returns is $\neg e_{ij}$-minimal.
- In its simplified exhaustive-enumeration form (`Bool+T1+T2`, Figure 4), DTC augments the propositional abstraction of $\varphi$ with Boolean atoms for $E_V$ and checks each total assignment on both original atoms and $E_V$ against the $T_1$- and $T_2$-solvers, learning conflict clauses on inconsistency.
- Under *Strategy 1* (Section 3, pp. 534–535), DTC learns mixed Boolean-and-theory conflict clauses via last-UIP, selects new interface equalities only after all original literals are assigned (always branching false first with early pruning before each selection), immediately learns $\mu^* \to \bigvee_{j=1}^k e_j$ upon any $e_{ij}$-deduction (unit-propagating $e_1$ when $k = 1$, or prioritizing $\neg e_1, \dots, \neg e_k$ when $k > 1$), and — **Step 5, when both $T_i$-solvers are $e_{ij}$-deduction complete** — stops and returns SAT as soon as a total assignment $\mu$ propositionally satisfying $\varphi$ is both $T_1$- and $T_2$-satisfiable and neither solver performs an $e_{ij}$-deduction from $\mu$, without enumerating the remaining unassigned interface equalities.

**Theorem (Bruttomesso et al., LPAR 2006, Sections 4–5, Theorems 1 and 2; AMAI 2009, Section 5).** Let $\varphi$ be a purified $(T_1 \cup T_2)$-formula and let $\mu$ be a **total assignment propositionally satisfying $\varphi$**. Suppose DTC under Strategy 1 proves the $(T_1 \cup T_2)$-consistency (respectively $(T_1 \cup T_2)$-inconsistency, returning a conflict set $\eta$) of $\mu$.

1. *$e_{ij}$-deduction-complete solvers (Theorem 1):* If both $T_i$-solvers are $e_{ij}$-deduction complete, then the number of Boolean branches $\mathrm{dtc\_br}$ performed by DTC on $\mu$ satisfies $\mathrm{dtc\_br} \le \mathrm{no\_br}$, where $\mathrm{no\_br}$ is the number of branches in a corresponding Nelson–Oppen proof of the consistency (respectively inconsistency) of $\mu$.
2. *$\neg e_{ij}$-minimal solvers without full deduction completeness (Theorem 2):* If both $T_i$-solvers are $\neg e_{ij}$-minimal (with limited or no $e_{ij}$-deduction capability), then the total number of Boolean branches $\mathrm{dtc\_br}$ and $e_{ij}$-deductions $\mathrm{dtc\_ded}$ performed by DTC on $\mu$ satisfies $\mathrm{dtc\_br} + \mathrm{dtc\_ded} \le \mathrm{no\_br} + \mathrm{no\_ded}$ relative to a corresponding Nelson–Oppen proof for $\mu$.

## Depends on

- [DPLL modulo theories transition system](../../satisfiability-modulo-theories/dpll-modulo-theories-transition-system.md)
- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Theory solvers for DPLL(T)](../../satisfiability-modulo-theories/theory-solvers-for-dpll-t.md)

## Proof depends on

- [Final states of DPLL modulo theories](../../satisfiability-modulo-theories/final-states-of-dpll-modulo-theories.md)
- [Nelson–Oppen combination of decision procedures](../../satisfiability-modulo-theories/nelsonoppen-combination-of-decision-procedures.md)
- [Purification into separate form](../../satisfiability-modulo-theories/purification-into-separate-form.md)

## Sources

- R. Bruttomesso, A. Cimatti, A. Franzén, A. Griggio, and R. Sebastiani, "Delayed theory combination vs. Nelson–Oppen for satisfiability modulo theories: a comparative analysis", in *LPAR 2006*, LNCS 4246, Springer, 2006, pp. 527–541, author's copy [https://es-static.fbk.eu/people/griggio/papers/lpar06_dtc.pdf](https://es-static.fbk.eu/people/griggio/papers/lpar06_dtc.pdf) (Sections 2.1, 3, 4, and 5, Figure 4, Strategy 1, and Theorems 1 and 2: $\neg e_{ij}$-minimality, $e_{ij}$-deductions, Strategy 1 including Step 5 early termination, and comparative search-space bounds on total assignments $\mu$ satisfying $\varphi$), journal version *Annals of Mathematics and Artificial Intelligence* 55(1–2):63–99, 2009, [doi:10.1007/s10472-009-9152-7](https://doi.org/10.1007/s10472-009-9152-7) (Section 5: the DTC procedure).
