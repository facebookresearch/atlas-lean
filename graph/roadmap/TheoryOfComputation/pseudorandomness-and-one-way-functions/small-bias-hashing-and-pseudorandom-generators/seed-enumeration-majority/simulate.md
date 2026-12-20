# Majority simulation with deterministic ties

On source value $x$, select true exactly
when more than half of the $d$ recorded answers are true. A tie selects false. No further
random input is used once the source value has been received.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.15, p. 177; §6.4, Problem 6.2(1), p. 203; The source votes over the seeds and permits arbitrary ties in the exercise; this simulator returns false on a tie.
