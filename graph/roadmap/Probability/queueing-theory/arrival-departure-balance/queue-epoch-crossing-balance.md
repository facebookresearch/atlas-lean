# Arrival and departure queue lengths on a finite observation interval

Suppose every
event changes the queue length by one. At each level the arrival count and the departure count
differ by at most one. For any set of levels $S$, their signed difference is the change in the
number of levels of $S$ strictly below the queue length, from the initial to the final epoch.
If the total arrival and departure counts $A,D$ are positive, the two empirical fractions
for $S$ differ by at most $|A-D|/\max(A,D)$.

## Sources

- N. D. van Foreest, *Level Crossing and Balance Equations*, [§4.6, (4.6.3)](https://nicky.vanforeest.com/courses/sor/level_crossing.html), for the single-level discrepancy. The endpoint identity and uniform fraction bound are derived here.
- I. Adan and J. Resing, *Queueing Systems* (2015), [§7.1, pp. 61–62](https://www.win.tue.nl/~iadan/queueing.pdf#page=62), for comparing pre-arrival and post-departure counts by crossings.
