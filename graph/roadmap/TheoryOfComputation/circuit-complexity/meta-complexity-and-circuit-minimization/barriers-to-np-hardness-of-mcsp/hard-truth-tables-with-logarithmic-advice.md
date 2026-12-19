# Selecting a hard truth table with logarithmic advice

Let $T\subseteq\{0\}^*$ be in $\mathrm{NP}$ but not in deterministic time $2^{n^{\varepsilon}}$ for some $\varepsilon>0$. Suppose $T$ has a polynomial-time truth-table reduction to MCSP, and fix $0<\delta<\varepsilon$. There is a deterministic polynomial-time algorithm with an advice string of $O(\log n)$ bits depending only on $n$ which, on $0^n$, outputs a string $x_n$. At infinitely many $n$, that string is the truth table of a Boolean function of circuit complexity at least $n^{\delta}$.

## Proof sketch

The advice selects only well-formed MCSP queries $(x,k)$: $x$ must be a binary truth table of power-of-two length and $k$ a nonnegative integer. A malformed query receives the answer no but cannot supply the hard truth table. One advice bit says whether the list contains a well-formed negative query with $k\ge n^{\delta}$. If it does, the rest of the advice identifies the first such query. Its index takes only logarithmically many bits because the list is polynomial in $n$. The algorithm outputs that query's truth table, which needs more than $k$ gates. When the bit is zero, the algorithm outputs $0^n$; no hardness is required of that output.

## Depends on

- [The hard tally language hypothesis](hard-tally-language-hypothesis.md)
- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Finite-alphabet TM2 with binary input and output](../../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

- [A hard tally language forces large negative MCSP queries](large-negative-mcsp-queries.md)

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Section 2 and Definition 2.1, p. 239 (truth tables and MCSP instances); Claim 4.3.2 and its proof, p. 244.
