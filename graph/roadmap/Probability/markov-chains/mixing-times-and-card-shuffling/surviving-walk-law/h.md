# Backward survival weight at a state

For a finite walk with nonnegative step weights $K$, masks $A$ and horizon $n$, start at state
$u$ and time $i≤n$. Sum the remaining path weights including the masks at both $i$ and $n$.
This is a survival probability for stochastic rows. The natural difference $n-i$ is clipped
outside the intended interval; before the horizon it counts the remaining steps exactly.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96, propagates fixed-mask mass forward. This statewise backward vector for varying masks is defined here using finite path sums.
