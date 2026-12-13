# Occurrences of a digit block in a base-$B$ expansion

Let $B \ge 2$ and let $w$ be a nonempty word over the digits $\{0, 1, \ldots, B-1\}$. For an
integer $n \ge 1$, $a_{w,B}(n)$ is the number of positions, overlapping ones included, at which $w$
occurs as a contiguous block of digits in the base-$B$ expansion of $n$. When $w$ contains a
nonzero digit, the expansion is read with arbitrarily many zeros prepended, so an occurrence may
begin in these zeros; when $w$ consists only of zeros, the expansion without leading zeros is read.
For example, in base $2$, $a_{11,2}(15) = 3$, $a_{010,2}(5) = 1$ and $a_{00,2}(4) = 1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-P. Allouche and J. O. Shallit, *Infinite products associated with counting blocks in binary
  strings*, Journal of the London Mathematical Society (2) 39 (1989), 193–204, §II: the counting
  function in base $2$, its convention on leading zeros and these examples. Author copy:
  <https://cs.uwaterloo.ca/~shallit/Papers/ip0.pdf>.
- J.-P. Allouche, Y. Hu and C. Morin, *Ellipsephic harmonic series revisited*, Acta Mathematica
  Hungarica 173 (2024), 461–470, <https://doi.org/10.1007/s10474-024-01448-5>, §2: the same
  function in base $B$; the proof of Proposition 1 reads the all-zero words without leading zeros.
  Authors' version: <https://arxiv.org/abs/2403.05678>.
