# Hitting probability by a finite horizon

The finite-horizon hitting recursion for a
target set $B$: `hitBy B n x` is $1$ when $x\in B$; otherwise it is $0$ for $n=0$ and, for
$n+1$, the average over edge labels of `hitBy B n` at the neighbour along that label.
`target_visit_probability` identifies it with the probability, starting at $x$, of a visit to
$B$ by time $n$, counting time zero.

## Sources

- Levin and Peres, *Markov Chains and Mixing Times*, second edition, [§1.5.2, p. 10](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=26), for hitting times including time zero. The finite-horizon recursion for a target set is used here.
