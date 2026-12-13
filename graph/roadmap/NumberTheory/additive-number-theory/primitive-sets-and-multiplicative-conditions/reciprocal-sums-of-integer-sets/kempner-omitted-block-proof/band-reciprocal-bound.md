# Reciprocal sum of block-avoiding integers of a given length

Let $B \ge 2$, let $w$ be a nonempty word of length $\ell$ over the digits $\{0, \ldots, B-1\}$,
and let $a_{w,B}(n)$ be the number of occurrences of $w$ in the base-$B$ expansion of $n$, read
with leading zeros unless $w$ consists only of zeros. Let $D \ge 1$, and write $D = q\ell + r$ with
integers $q \ge 0$ and $0 \le r < \ell$. Then

$$
\sum_{\substack{B^{D-1} \le n < B^{D} \\ a_{w,B}(n) = 0}} \frac{1}{n} \;\le\; B\,(1 - B^{-\ell})^{q}.
$$

## Depends on

- [Occurrences of a digit block in a base-$B$ expansion](../../../../digits-numeration/digit-properties/digit-block-occurrences.md)

## Proof depends on

- [Counting integers of a given length that avoid a digit block](aligned-block-count.md)

## Sources

- J.-P. Allouche, Y. Hu and C. Morin, *Ellipsephic harmonic series revisited*, Acta Mathematica
  Hungarica 173 (2024), 461–470, <https://doi.org/10.1007/s10474-024-01448-5>, §2, first paragraph
  (convergence by a counting argument). Authors' version: <https://arxiv.org/abs/2403.05678>.
- J.-P. Allouche and J. O. Shallit, *Infinite products associated with counting blocks in binary
  strings*, Journal of the London Mathematical Society (2) 39 (1989), 193–204, §III, proof of
  Lemma 1, where the count of block-avoiding integers bounds the partial sums of the series; here
  each of the integers counted is at least $B^{D-1}$. Author copy:
  <https://cs.uwaterloo.ca/~shallit/Papers/ip0.pdf>.
