# A simultaneous track step

In a nonhalting state the transition reads all tracks at the
common head, writes one symbol per track there, changes state and displaces the common head by
$-1$, $0$ or $1$. States 1 and 2 are absorbing.

## Sources

- Jeff Erickson, *Models of Computation*, Lecture 6, “Turing Machines” (Fall 2016, compiled December 28, 2018), §6.6 “Multiple Tracks”, printed p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Simultaneous read and write; this ATLAS variant uses a two-sided tape, permits staying put and fixes halted states.
