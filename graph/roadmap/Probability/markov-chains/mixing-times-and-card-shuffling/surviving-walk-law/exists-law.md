# Surviving-path PMF and its state marginals

For a finite state space, nonnegative initial and transition weights, masks through time $n$
and strictly positive surviving weight $Z$, there is a PMF whose atom at each path equals its
bridge product. At any $t≤n$, the probability of state $u$ is the forward weight that reaches
$u$ having passed earlier masks, times its backward probability of passing the current and
remaining masks, divided by $Z$. For general weights these factors are masses; when the input
laws are stochastic they have their usual probability interpretation.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96, propagates prefix mass. The bridge PMF and its smoothing identity are derived here using the finite forward–backward formula.
