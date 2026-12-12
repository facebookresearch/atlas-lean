# Emerson–Halpern theorem: incomparability of CTL and LTL inside CTL*

Branching-time temporal logic ($\mathrm{CTL}$) and linear-time temporal logic ($\mathrm{LTL}$) have strictly incomparable expressive power over finite-state Kripke structures, while both sit strictly inside the unified logic $\mathrm{CTL}^*$.

**Theorem (Emerson and Halpern, 1986).** Over the class of all finite (and infinite) total Kripke structures with atomic propositions:

1. (**$\mathrm{CTL} \not\subseteq \mathrm{LTL}$**) There exist $\mathrm{CTL}$ state formulas—for example, $\mathbf{AG}\,\mathbf{EF}\, p$ ("from every reachable state, $p$ remains reachable along some path")—that are not equivalent to any $\mathrm{LTL}$ formula (interpreted universally over all computation paths from the initial state).
2. (**$\mathrm{LTL} \not\subseteq \mathrm{CTL}$**) There exist $\mathrm{LTL}$ formulas—for example, $\mathbf{F}\mathbf{G}\, p$ ("eventually $p$ holds forever along every path")—that are not equivalent to any $\mathrm{CTL}$ state formula.

Consequently, $\mathrm{CTL}$ and $\mathrm{LTL}$ are expressively incomparable, and both are strictly less expressive than $\mathrm{CTL}^*$.

## Depends on

- [The CTL embedding preserves semantics on serial systems](ctl-state-and-path-formulas/embed-ctl-sat.md)
- [The LTL embedding preserves semantics on every sequence](ctl-state-and-path-formulas/embed-ltl-sat.md)

## Proof depends on

- [The CTL embedding preserves semantics on serial systems](ctl-state-and-path-formulas/embed-ctl-sat.md)
- [The LTL embedding preserves semantics on every sequence](ctl-state-and-path-formulas/embed-ltl-sat.md)

## Expansion

Formalize equivalence of state formulas across all serial Kripke structures. Prove both separations: (1) (**$\mathsf{AG}\,\mathsf{EF}\,p \notin \mathsf{LTL}$**) Construct two pointed Kripke structures $M_1, M_2$ having identical sets of trace paths (so they satisfy identical $\mathsf{LTL}$ formulas $\mathsf{A}\psi$), where $M_1$ satisfies $\mathsf{AG}\,\mathsf{EF}\,p$ and $M_2$ has an early nondeterministic branch to a state with no reachable $p$-state; (2) (**$\mathsf{A}\,\mathsf{FG}\,p \notin \mathsf{CTL}$**) Construct the Emerson–Halpern family of finite Kripke structures $(A_n, B_n)$ (chains of length $n$ with $p$-loops and a reset edge) and prove by structural induction on $\mathsf{CTL}$ formula depth $d < n$ that $A_n$ and $B_n$ satisfy the exact same $\mathsf{CTL}$ formulas of depth $\le d$, whereas $A_n \models \mathsf{A}\,\mathsf{FG}\,p$ and $B_n \not\models \mathsf{A}\,\mathsf{FG}\,p$.

## Sources

- E. A. Emerson and J. Y. Halpern, "'Sometimes' and 'not never' revisited: on branching versus linear time temporal logic", *Journal of the ACM* 33(1) (1986), 151–178 (conference version: *POPL 1983*, 127–140).
