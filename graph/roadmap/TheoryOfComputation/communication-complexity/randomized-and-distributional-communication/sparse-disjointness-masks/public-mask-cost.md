# Public masks for sparse disjointness

A uniform mask is a random subset of a finite
universe, all subsets equally likely. For a given set $X$, try independent masks until one
contains $X$. Its one-based index has expectation $2^{|X|}$. Conditional on containing $X$,
a mask keeps each element outside $X$ with probability $1/2$. For disjoint inputs $X,Y$ this
halves both expected residual sizes when each player intersects their set with the other's
mask. For any finite round budget, charging $2+2(|X|+|Y|)$ per active round and two at
termination gives expected total charge at most $6(|X|+|Y|)+2$. A round is active only when
both inputs are nonempty; the bound is for the charge, not a fixed transcript length.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
