# Kempner convergence for an omitted digit block

Fix a nonempty finite word $w$ in the decimal digits $0,\ldots,9$. Let
$A_w$ be the positive integers whose usual decimal expansion, with no
leading zeroes, contains no contiguous occurrence of $w$. Then

$$
\sum_{n\in A_w}\frac1n<\infty.
$$

Occurrences are forbidden at every position, not merely at aligned block
boundaries. Words starting with zero and words with overlapping possible
occurrences are included. The one-digit case $w=9$ is the classical
Kempner series; the block formulation also covers, for example, omission
of $42$.

## Depends on

The decimal-word avoidance set is defined above.

## Proof depends on

- [Reciprocal sum of block-avoiding integers of a given length](kempner-omitted-block-proof/band-reciprocal-bound.md)
- [Convergence of the reciprocal series over integers avoiding a digit block](kempner-omitted-block-proof/block-avoiding-reciprocal-series.md)

## Expansion

When $w$ starts with $0$ and contains a nonzero digit, $A_w$ can be larger (for $w = 05$ it contains
$5$). The same bound holds without padding. For $D=q\ell+r$ ordinary digits, each of the $q$ disjoint low blocks excludes $w$, leaving at most $10^r(10^\ell-1)^q$ choices. Sum the same digit-band bounds as below.

## Remarks

The [proof steps](kempner-omitted-block-proof/README.md) count occurrences as the cited sources do,
by the [number of occurrences of a digit block](../../../digits-numeration/digit-properties/digit-block-occurrences.md)
$a_{w,10}$, which reads the expansion with leading zeros unless $w$ consists only of zeros. For
$\ell = |w|$ and $D = q\ell + r$ with $0 \le r < \ell$, the part of the series over the integers
with exactly $D$ digits is at most $10(1 - 10^{-\ell})^{q}$; each $q$ occurs for at most $\ell$
values of $D$, so the series over the integers $n \ge 1$ with $a_{w,10}(n) = 0$ is at most
$\ell \cdot 10^{\ell + 1}$. When $w$ does not start with $0$, or consists only of zeros, the two
conventions agree (all-zero words use no padding), so the steps above also bound the ordinary-expansion series.

## Sources

- Jean-Paul Allouche, Yining Hu and Claude Morin, *Ellipsephic harmonic
  series revisited*, Acta Mathematica Hungarica 173 (2024), 461–470,
  <https://doi.org/10.1007/s10474-024-01448-5>. Section 2, opening paragraph,
  states convergence for a fixed number of possibly overlapping occurrences
  of any nonempty block; take base $B=10$ and occurrence count $k=0$.
  Readable authors' version: <https://arxiv.org/pdf/2403.05678>.
- A. J. Kempner, *A Curious Convergent Series*, American Mathematical Monthly
  21 (1914), 48–50 (the classical single omitted digit).
