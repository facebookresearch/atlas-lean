# A leg serves its requested interval without reversing its assigned direction

Requests are recorded latest first. The allowance is an upper bound: an unchanged
direction does not consume it, and a change costs one even if that leg has length zero.
The initial point and initial direction are supplied separately.

## Sources

- J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December 2018, Lecture 6, §6.2, unit tape motion, p. 3, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies unit tape travel. The service schedule is local. Defined here.
