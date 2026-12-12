# Uniform traversal characterizes containment up to bounded regular resynchronization

Let $T_1,T_2$ be two-way nondeterministic transducers over the same finite input and output
alphabets, operating on nonempty inputs. Write $T_1\preceq T_2$ when a single bounded regular
resynchronizer can turn runs of $T_2$ into matches for every origin graph of $T_1$.

Then $T_1\preceq T_2$ if and only if there is a nonnegative integer $k$ such that for **every**
origin graph $\sigma'$ of $T_1$ there is an origin graph $\sigma$ of $T_2$ with the same input
and output for which $(\sigma,\sigma')$ has $k$-traversal. The bound is chosen before either
run; the matching run may depend on $\sigma'$. The old origins counted in the traversal belong
to $T_2$.

A bounded witness gives a uniform traversal bound on all its pairs. In the other direction, one
bounded regular resynchronizer covers all pairs with the chosen bound, so it works for every
required match.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Bounded traversal of a pair of origin graphs](traversal-of-origin-graphs.md)

## Proof depends on

- [One bounded resynchronizer covers every pair with a given traversal bound](one-bounded-resynchronizer-for-each-traversal-bound.md)
- [An MSO resynchronizer is bounded exactly when it has limited traversal](limited-traversal-characterizes-bounded-mso-resynchronizers.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §4.2, Theorem 17.
