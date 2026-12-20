# A frontier is a closed interval of terminal addresses, or empty if no schedule fits

For a right-going leg only the smallest eligible predecessor endpoint matters. For a
left-going leg only the largest matters. Eligible predecessor directions are the same
direction and, when one turn can be spent, its opposite. Empty request intervals are
permitted and correctly kill the frontier.

## Sources

- J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December 2018, Lecture 6, §6.2, unit tape motion, p. 3, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies a head position. This reversal frontier is local. Defined here.
