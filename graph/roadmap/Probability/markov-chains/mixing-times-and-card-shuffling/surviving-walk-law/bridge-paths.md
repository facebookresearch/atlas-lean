# Product of bridge transitions is the conditioned path law

On a finite state set, for nonnegative initial weights $μ$, step weights $K$, masks $A_i$ and
$n$ steps, the product of the bridge start and its $n$ transitions equals the original path
weight divided by $Z$ if every mask is satisfied, and zero otherwise. Summed over all paths
this is one for $Z>0$ and zero for $Z=0$. For probability inputs it is exactly conditioning on
survival, not independent per-step resampling on the currently allowed neighbors.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96, concerns unnormalized survival of a fixed-mask regular walk. The normalized pathwise product identity is derived here.
