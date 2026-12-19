# Discriminator representation of Jensen–Shannon divergence

For two probability laws
$p,q$ on a finite alphabet let $J$ be the sum, in nats, of their divergences to their midpoint.
Score a discriminator $h$ by $\sum_x[p_x\log h_x+q_x\log(1-h_x)]$. Its predictions must lie
in $[0,1]$, with $h_x>0$ wherever $p_x>0$ and $h_x<1$ wherever $q_x>0$. The greatest score is
$J-2\log2$. It is attained by $h_x=p_x/(p_x+q_x)$ at every positive-mass atom; on a common
zero atom the prediction does not matter. Zero-weight terms are counted as zero.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §7.13, Example 7.5, pp. 149–150, gives the variational score for open-interval predictions. With the sum normalization (7.8), p. 117, substituting $g=\log(2h)$ in the first display gives two copies of $\log 2$, not one as in the reparametrized display. This formalization proves the exact maximum and exhibits an optimizer allowing supported boundary predictions. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
