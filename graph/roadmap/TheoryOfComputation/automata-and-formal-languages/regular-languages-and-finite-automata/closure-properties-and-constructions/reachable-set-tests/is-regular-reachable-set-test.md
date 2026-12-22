# A test of the full reachable set is regular

If a finite-state nondeterministic automaton
has reachable state set $R(w)$ after the word $w$, then $\{w:R(w)\in\mathcal F\}$ is regular
for any fixed family $\mathcal F$ of state sets. The initial set may be empty or have several
members, and the alphabet may be infinite.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 2(a–c), pp. 15–16, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for regularity for three tests on final states, with a single initial state. The arbitrary family of reachable-set tests and the unrestricted initial set and alphabet are treated here.
