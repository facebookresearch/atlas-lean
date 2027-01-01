# Unambiguous register automata

A [register automaton without guessing](register-automaton.md) is *unambiguous* (a URA) if each finite input word, including the empty word, has at most one [accepting run](language.md) counted by its trace. For a word of length $n$, a trace is the sequence of $n+1$ configurations, each consisting of the control state and all register contents, from the initial configuration through the final one. Different choices of rules giving the same sequence count as one trace.

## Sources

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 5.
