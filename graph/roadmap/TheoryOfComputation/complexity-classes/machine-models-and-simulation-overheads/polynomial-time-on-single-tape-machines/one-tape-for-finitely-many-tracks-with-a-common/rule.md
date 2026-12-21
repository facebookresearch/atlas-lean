# Shared-head transition table

With $k$ tracks of alphabets $\Gamma_i$ and $q+3$ states,
a rule reads the state and the column under the common head. It gives a new state, one symbol to
write on each track, and a single move (left, stay or right). States 0, 1 and 2 are the initial,
accepting and rejecting states; the entries for 1 and 2 are not executed.

## Sources

- Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016, compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Shared-head rule; stationary moves and numbered states follow the ATLAS one-tape model.
