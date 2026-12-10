# Rabin Tree Automaton

Rabin tree automaton with finite `Q` and `A`, an initial state, a transition relation on
`Q × A × Q × Q` and a set of pairs `(E, F)`; a run is successful when for each path there exists a
pair such that some state of `E` occurs infinitely often on the path and no state of `F` does
(matching the word convention). Different paths may use different pairs.
