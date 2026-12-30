# Nondeterministic register automata without guessing

Fix a relational structure $M$ on a set $A$ of atoms, a label set $S$, a set $Q$ of control states and a number $r\geq 0$ of registers. A *nondeterministic register automaton* (NRA) without guessing consists of two subsets of $Q$ (initial and accepting states) and a finite set of rules. The definition of the machine itself does not require $S$ or $Q$ to be finite.

A rule specifies a source state, a label in $S$, a guard, an optional register to write and a target state. The guard is a quantifier-free formula built from truth, falsity, equality and the relations of $M$ by negation, conjunction and disjunction. Its variables are the registers and the current input atom. The only possible write stores that atom. With zero registers every rule leaves the registers unchanged.

## Sources

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 5.
