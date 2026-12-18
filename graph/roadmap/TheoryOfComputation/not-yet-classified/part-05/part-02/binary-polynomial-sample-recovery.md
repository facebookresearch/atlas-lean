# Uniform evaluation samples identify low-degree binary polynomials

On $n$ bits allow all squarefree monomials of degree at most $d$; write $D$ for their count.
Among ordered samples of $m$ inputs, at most $(2^D-1)(2^n-2^{\max\{n-d,0\}})^m$ fail to
distinguish all coefficient vectors over the binary field. A sample distinguishes them if
any two different vectors give different evaluations at some sampled point. Inputs may
repeat. Dividing the count by $2^{nm}$ gives a failure-probability bound for independent
uniform samples, simultaneously for every target polynomial.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 6.30(a), p. 167, asks for high-probability uniqueness from sufficiently many examples for a fixed bounded-degree polynomial. The stated explicit count of samples failing simultaneous identification of coefficient vectors is proved here; no runtime is claimed.
