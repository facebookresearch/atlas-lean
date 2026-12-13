# Counting integers of a given length that avoid a digit block

Let $B \ge 2$, let $w$ be a nonempty word of length $\ell$ over the digits $\{0, \ldots, B-1\}$,
and let $a_{w,B}(n)$ be the number of occurrences of $w$ in the base-$B$ expansion of $n$, read
with leading zeros unless $w$ consists only of zeros. Let $D \ge 1$, and write $D = q\ell + r$ with
integers $q \ge 0$ and $0 \le r < \ell$. Then the number of integers $n$ with
$B^{D-1} \le n < B^{D}$ and $a_{w,B}(n) = 0$ is at most

$$
B^{r}\,(B^{\ell} - 1)^{q}.
$$

## Depends on

- [Occurrences of a digit block in a base-$B$ expansion](../../../../digits-numeration/digit-properties/digit-block-occurrences.md)

## Proof depends on

None.

## Sources

- J.-P. Allouche, Y. Hu and C. Morin, *Ellipsephic harmonic series revisited*, Acta Mathematica
  Hungarica 173 (2024), 461–470, <https://doi.org/10.1007/s10474-024-01448-5>, §2, first paragraph:
  for every base $B \ge 2$ and every nonempty block, the reciprocal series over the integers with a
  given number of occurrences converges, by a counting argument that replaces the base by one of
  its powers for a block, the proof being referred to Allouche and Shallit, Lemma 1. Authors'
  version: <https://arxiv.org/abs/2403.05678>.
- J.-P. Allouche and J. O. Shallit, *Infinite products associated with counting blocks in binary
  strings*, Journal of the London Mathematical Society (2) 39 (1989), 193–204, §III, proof of
  Lemma 1: in base $2$, with $b = 2^{|w|}$, the integers below a power of $b$ are counted through
  their base-$b$ digits. The bound above makes that count within the integers of exactly $D$
  digits, whose $q$ lowest blocks of $\ell$ digits are blocks of the expansion. Author copy:
  <https://cs.uwaterloo.ca/~shallit/Papers/ip0.pdf>.
