# Convergence of the reciprocal series over integers avoiding a digit block

Let $B \ge 2$, let $w$ be a nonempty word over the digits $\{0, \ldots, B-1\}$, and let $a_{w,B}(n)$
be the number of occurrences of $w$ in the base-$B$ expansion of $n$, read with leading zeros unless
$w$ consists only of zeros. Then the series

$$
\sum_{\substack{n \ge 1 \\ a_{w,B}(n) = 0}} \frac{1}{n}
$$

converges.

## Depends on

- [Occurrences of a digit block in a base-$B$ expansion](../../../../digits-numeration/digit-properties/digit-block-occurrences.md)

## Proof depends on

- [Reciprocal sum of block-avoiding integers of a given length](band-reciprocal-bound.md)

## Sources

- J.-P. Allouche, Y. Hu and C. Morin, *Ellipsephic harmonic series revisited*, Acta Mathematica
  Hungarica 173 (2024), 461–470, <https://doi.org/10.1007/s10474-024-01448-5>, §2, first paragraph:
  for every base $B \ge 2$, every block and every number $k$ of occurrences, the reciprocal series
  over the integers with exactly $k$ occurrences of the block converges; this page is the case
  $k = 0$. Authors' version: <https://arxiv.org/abs/2403.05678>.
