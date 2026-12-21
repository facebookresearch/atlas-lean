# The explicit run list extends each history by each allowed next state exactly once

Entries store their current endpoint and their earlier states in reverse order. Repeated
initial entries count with their multiplicity, just as multiple initial copies do in a vector.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4, NFA runs, pp. 1–3, and §4.5, subset construction, pp. 5–6, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture specifies nondeterministic transitions. Defined here.
