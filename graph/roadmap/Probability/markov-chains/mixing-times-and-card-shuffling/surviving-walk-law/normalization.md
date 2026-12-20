# Normalization, including impossible rows and zero survival

For a finite horizon $n$, a probability start $μ$, stochastic nonnegative step weights $K$
and allowed sets $A_i$, the total survival weight $Z$ is at most one. The bridge start sums
to one when $Z>0$ and to zero otherwise. At $i\lt n$ each bridge row sums to one precisely on
states with positive backward survival and is zero elsewhere. If $Z=0$, every path satisfying
the masks has zero original probability, so no normalized conditional law is asserted.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, Claim 4.20, p. 96, identifies total fixed-mask survival mass. These probability and impossible-event conclusions for the bridge are proved here.
