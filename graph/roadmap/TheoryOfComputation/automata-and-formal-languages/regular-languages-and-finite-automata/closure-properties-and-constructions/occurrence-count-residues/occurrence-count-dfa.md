# Occurrence-counter automaton

Pair the prefix matcher for $u$ with a counter in
$\mathbb Z/m\mathbb Z$. Count a hit whenever the next matcher state ends in $u$; the state
is retained even after a hit. For the empty pattern, count the initial boundary as well.
The target counter value is $r$.

## Sources

- Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, Exercise 1(e), printed p. 21 (PDF p. 56), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The requested DFA is for binary $0110$ parity; the modular construction here is general.
