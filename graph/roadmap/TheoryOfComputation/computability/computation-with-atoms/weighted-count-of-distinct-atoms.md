# Counting distinct input atoms by weighted runs

A two-orbit weighted automaton over the rationals outputs the number of distinct atoms in its input word. Each distinct atom contributes one run, at its last occurrence rather than its first.

Use a start state $\bot$ and one state for each atom. Only $\bot$ has initial weight one; all atom states have final weight one and $\bot$ has final weight zero. On letter $a$, a run in $\bot$ may stay there or go to state $a$. A run in state $a$ may stay there on any letter different from $a$. These transitions have weight one and all unspecified weights are zero.

A run contributing to the answer must leave $\bot$ exactly once. If it leaves for atom $a$ before the last occurrence of $a$, that later occurrence kills the run. Leaving at the last occurrence of $a$ determines exactly one contributing run. Thus the empty word gives zero, and a nonempty word consisting of copies of one atom gives one, irrespective of its length.

## Depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Proof depends on

- [Weighted orbit-finite automata and register representations](weighted-orbit-finite-automata.md)

## Sources

- Mikołaj Bojańczyk, Joanna Fijalkow, Bartek Klin and Joshua Moerman, [Orbit-Finite-Dimensional Vector Spaces and Weighted Register Automata](https://doi.org/10.46298/theoretics.24.13), *TheoretiCS* 3, article 13 (2024), §3, Example 3.2 (specialized to equality atoms).
