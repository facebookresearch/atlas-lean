# Rightmost marks persist down a witness column

Let $A$ be a nonempty set, let $d_{i,j}\subseteq A$ ($0\le i,j\le5$, with integer indices) and $\mathrm{rt}\subseteq A$ be subsets, and let $R\subseteq A\times A$ be a binary relation. For an integer $k$, write $[k]_6$ for its remainder in $\{0,\ldots,5\}$. Assume that for every $0\le i,j\le5$ and all $a\in d_{i,j}$ and $b\in d_{i,[j-1]_6}$ with $aRb$, one has $a\in\mathrm{rt}$ if and only if $b\in\mathrm{rt}$. Fix $0\le i,j\le5$ and an integer $m\ge0$. If $a_0,\ldots,a_m\in A$ satisfy $a_k\in d_{i,[j-k]_6}$ for $0\le k\le m$ and $a_kRa_{k+1}$ for $0\le k<m$, then $a_0\in\mathrm{rt}$ implies $a_k\in\mathrm{rt}$ for every $0\le k\le m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", Annals of Pure and Applied Logic 173(1), 2022, article 103042, doi:10.1016/j.apal.2021.103042; arXiv:2006.11169v1, Section 4.2, p. 45, equation (67) and the downward-witness argument immediately after equation (69).
