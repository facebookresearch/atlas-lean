# Range-request tree

At depth budget $d$ one may already return an answer. A request
at budget $d+1$ chooses from $m+1$ values and branches to a new tree of budget $d$, so every
later range may depend on the entire history. Neither the leaf alphabet nor the set of trees
needs to be finite.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 2.2, p. 41, allows sampling a range whose size was computed earlier. This finite-depth tree represents the resulting adaptive requests.
