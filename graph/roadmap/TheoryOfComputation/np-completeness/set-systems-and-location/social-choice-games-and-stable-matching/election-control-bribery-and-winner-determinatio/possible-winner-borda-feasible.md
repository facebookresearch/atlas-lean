# Feasible instances of POSSIBLE WINNER for Borda

In POSSIBLE WINNER for Borda: there are lists `P v`, one per voter `v`, each a permutation of the list `C` that ranks `a` before `b` whenever voter `v` lists `(a, b)`, such that `c` has a higher Borda score than every other alternative. Positions in a list are given by `List.idxOf`, an element missing from the list getting the list's length. In a well-formed instance each `P v` is a linear order extending the voter's strict partial order, so `c` is the unique Borda winner.
