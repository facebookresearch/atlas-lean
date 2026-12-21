# Normalizing a random table gives a small-bias distribution

On $n\ge2$ sign bits,
include each string independently with probability $p>2\sqrt{n/2^n}$. Write $t=2\sqrt{n/2^n}$.
With probability at least $1-2^{-n}$ the set is nonempty, and averaging over it gives a mean
of magnitude at most $t/(p-t)$ for each nonconstant parity (a product over a nonempty
set of input signs). The mean under this law is the indicator's parity coefficient divided
by its constant coefficient, the set's uniform density.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 6.1, pp. 143–144, bounds the unnormalized indicator coefficients. The nonemptiness and normalized parity-bias bound $t/(p-t)$ when $p>t$ are proved here.
