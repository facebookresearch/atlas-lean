# Single-tape simulator

For $k$ finite track alphabets with specified blanks, the simulator
uses the same $q+3$ states and reads and writes a code for a full column in a single transition.
It makes the move specified by the shared-head rule. An unused padding symbol reads as the
all-blank column. The underlying machine has a two-sided tape and absorbing accept/reject states.

## Sources

- Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016, compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Product-symbol simulation on the ATLAS two-sided machine, without the lecture's left-boundary crash.
