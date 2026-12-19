# Forced projections and forbidden neighbors count all separate final sets

A reachable positive pair forces both endpoints into the respective final sets.
For any chosen left set containing its forced projection, remove right neighbors of
reachable negative pairs. If the forced right projection still fits, every subset of
the remaining optional right states gives one solution. Feasibility itself is tested
at the two forced projections. Unreachable endpoints can contribute free choices.

## Sources

- J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3, §3.2, runs and accepting states, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives finite-state acceptance. The factor count is local. Proved here.
