# Projections on few coordinates determine a multiset of points

Let $X$ be a set, let $n\ge1$ and $m\ge k\ge0$ be integers with $2^k>n$, and let $c_1,\ldots,c_n$ and $d_1,\ldots,d_n$ be points of $X^m$. Suppose that for every set $J$ of $k$ coordinates the families $(c_{i,J})_i$ and $(d_{i,J})_i$ of the restrictions to $J$ agree up to the order, that is, $d_{i,J}=c_{\tau(i),J}$ for some permutation $\tau$ of $\{1,\ldots,n\}$ that may depend on $J$. Then there is one permutation $\sigma$ with $d_i=c_{\sigma(i)}$ for all $i$.

## Depends on

None.

## Proof depends on

- [Signed point masses whose marginals on few coordinates vanish](signed-point-measures-with-vanishing-marginals.md)
- Two finite lists in which every element occurs equally often are permutations of each other (`List.perm_iff_count` in Mathlib), for the permutation $\sigma$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
