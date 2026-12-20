# Fraction selection by a residue

Write the fractions of a Fractran program, in their given order, as $n_1/d,\ldots,n_k/d$ with positive common denominator $d$. For a nonnegative integer $m$, let $\psi(m)$ be the first index $j$ with $d\mid m n_j$, undefined if there is none. If $N=qd+r$ with $0\le r<d$, then $\psi(N)$ and $\psi(r)$ are either both undefined or both defined with the same value. Moreover, for each positive divisor $b$ of $d$, one has $b\mid N$ if and only if $b\mid r$.

## Depends on

- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, [“On periodically iterated morphisms”](https://doi.org/10.1145/2603088.2603152), CSL-LICS 2014; [arXiv:1207.2336v1](https://arxiv.org/abs/1207.2336v1), Definition 2.1 and Lemma 3.2 in the common-denominator representation of §3.
