# A two-field short seed for testing low-order parities

For $\ell,b>0$ and $k\ge0$ there is a generator of $2^\ell$ binary output bits indexed by
$2^{2b}$ equally likely seeds. For every nonempty set of at most $k$ output positions,
let $N_0,N_1$ be the numbers of seeds giving even and odd parity there. Then
$0\le N_0-N_1\le 2^b\max\{k\ell-1,0\}$. In particular its absolute parity bias is
at most $k\ell/2^b$.
The construction encodes field power sums as coefficients of a second-field polynomial.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Theorems 6.30, 6.32 and 6.35, pp. 153–155, give small-bias and bounded-independence constructions and their asymptotic combination. The exact two-field parity count, seed cardinality and zero-order convention in this parametrization are proved here; no time bound is asserted.
