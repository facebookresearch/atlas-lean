# Emerson–Halpern theorem: expressive incomparability of CTL and LTL

Branching-time temporal logic ($\mathrm{CTL}$) and linear-time temporal logic ($\mathrm{LTL}$) have incomparable expressive power over total Kripke structures, while both sit strictly inside the unified logic $\mathrm{CTL}^*$.

**Theorem (Emerson and Halpern, 1986).** Over the class of all total (serial) Kripke structures with atomic propositions:

1. (**$\mathrm{CTL} \not\subseteq \mathrm{LTL}$**) There exist $\mathrm{CTL}$ state formulas—for example, $\mathsf{AG}\,\mathsf{EF}\, p$ ("from every reachable state, $p$ remains reachable along some path")—that are not equivalent to any $\mathrm{LTL}$ formula (interpreted universally over all computation paths from the initial state).
2. (**$\mathrm{LTL} \not\subseteq \mathrm{CTL}$**) There exist $\mathrm{LTL}$ formulas—for example, $\mathsf{FG}\, p$ ("eventually $p$ holds forever along every path")—that are not equivalent to any $\mathrm{CTL}$ state formula.

Consequently, $\mathrm{CTL}$ and $\mathrm{LTL}$ are expressively incomparable, and both are strictly less expressive than $\mathrm{CTL}^*$.

## Depends on

- [Embedding of CTL formulas as CTL$^{\ast}$ state formulas](ctl-state-and-path-formulas/embed-ctl.md)
- [Embedding of LTL formulas as CTL$^{\ast}$ path formulas](ctl-state-and-path-formulas/embed-ltl.md)

## Proof depends on

- [The CTL embedding preserves semantics on serial systems](ctl-state-and-path-formulas/embed-ctl-sat.md)
- [The LTL embedding preserves semantics on every sequence](ctl-state-and-path-formulas/embed-ltl-sat.md)

## Expansion

Prove both separations from Emerson and Halpern (1986) using [CTL satisfaction preservation](ctl-state-and-path-formulas/embed-ctl-sat.md) and [LTL satisfaction preservation](ctl-state-and-path-formulas/embed-ltl-sat.md): (1) (**$\mathsf{AG}\,\mathsf{EF}\, p \notin \mathrm{LTL}$**) Construct two total Kripke structures $M_1$ and $M_2$ having the exact same set of linear path traces (so every $\mathrm{LTL}$ formula assigns them the same truth value) where $M_1 \models \mathsf{AG}\,\mathsf{EF}\, p$ while $M_2$ contains a dead-end branch where $p$ never holds again; (2) (**$\mathsf{FG}\, p \notin \mathrm{CTL}$**) Construct an inductive family of pairs of total Kripke structures $(A_n, B_n)$ such that $A_n \models \mathsf{A}\mathsf{FG}\, p$ and $B_n \not\models \mathsf{A}\mathsf{FG}\, p$, yet $A_n$ and $B_n$ agree on all $\mathrm{CTL}$ formulas of modal nesting depth at most $n$ (by structural induction on $\mathrm{CTL}$ formulas).

## Sources

- E. A. Emerson and J. Y. Halpern, "'Sometimes' and 'not never' revisited: on branching versus linear time temporal logic", *Journal of the ACM* 33(1) (1986), 151–178, Sections 4–5 (conference version: *POPL 1983*, 127–140).
