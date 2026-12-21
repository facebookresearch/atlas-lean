# Parity-query cost of a binary affine membership test

Let $H$ be a surjective linear map from $n$ bits to $k$ bits over the binary field, and fix
a desired output $b$. A deterministic decision tree may adaptively query any parity, that
is, any binary linear functional of its input $x$. There exists a tree deciding $Hx=b$
using at most $d$ distinct parities on every run if and only if $k\le d$. Repeated queries
count once; the result includes $k=0$ and arbitrary right-hand sides.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Propositions 3.11–3.12, pp. 72–73, give Fourier formulas for subspaces and cosets; Exercises 3.26–3.27, pp. 87–88, concern parity decision trees. The exact adaptive parity-query cost for membership in the given affine fiber is proved here.
