# The language of a register automaton

Let $B$ be a [register automaton without guessing](register-automaton.md) over a relational structure on atoms $A$, with labels $S$. Its language $L(B)\subseteq(S\times A)^*$ consists of the words for which some run starts in an initial state with all registers empty and ends in an accepting state. The empty word is accepted exactly when some initial state is accepting.

A run takes one step per letter $(s,a)$. A rule must have the current state as source and label $s$. Every register mentioned in its guard must be defined, and the guard must hold for the stored values and input $a$. The step moves to the target state and writes $a$ to the designated register, if any, leaving every other register unchanged.

## Sources

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 5.
