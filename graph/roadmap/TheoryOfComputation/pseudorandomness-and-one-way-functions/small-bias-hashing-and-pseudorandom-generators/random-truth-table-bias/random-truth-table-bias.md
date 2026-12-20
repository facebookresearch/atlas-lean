# Parity bias of a random truth table

Independently include each of the $2^n$ sign
vectors with probability $p$, with $n\ge2$. For each coordinate set $S$, take the uniform
mean of the inclusion indicator times the product of signs in $S$. Except on an event of
probability at most $2^{-n}$, all these means differ from their targets by less than
$2\sqrt{n/2^n}$: the empty product has target $p$, and all other products have target zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 6.1, pp. 143–144, bounds all deviations of the coefficients of a biased random truth table by a non-strict threshold with failure at most $2^{-n}$ for $n>1$. The strict threshold in this formulation is proved here.
