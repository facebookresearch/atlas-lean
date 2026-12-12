# A hard tally language forces large negative MCSP queries

Let $T\subseteq\{0\}^*$ and $\varepsilon>0$ witness Hypothesis H: $T$ is in $\mathrm{NP}$ but not in deterministic time $2^{n^{\varepsilon}}$. Fix a polynomial-time truth-table reduction from $T$ to MCSP and an exponent $0<\delta<\varepsilon$. For infinitely many $n$, at least one **well-formed** query $(x,k)$ produced on $0^n$ satisfies both $k\ge n^{\delta}$ and $(x,k)\notin\mathrm{MCSP}$. Here $k$ is a nonnegative integer and $x$ is a binary truth table of length $2^m$ for some $m\ge 0$. The threshold is large relative to the **tally input length**, not to the length of $x$.

## Proof sketch

Answer malformed queries no. If there were only finitely many lengths with a well-formed large negative query, every well-formed query with $k\ge n^{\delta}$ could be answered yes outside those lengths. The reduction's smaller queries can be answered by enumerating circuits and checking them against the supplied truth tables. Hitchcock and Pavan bound the work per small query by $2^{O(n^{\delta}\log n)}$. There are polynomially many queries, so combining their answers would decide $T$ within the forbidden time bound.

## Depends on

- [The hard tally language hypothesis](hard-tally-language-hypothesis.md)
- [Polynomial-time truth-table reduction](polynomial-time-truth-table-reduction.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on

- [Exhaustive search for small-threshold MCSP queries](small-threshold-mcsp-queries.md)

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Definition 2.1 and the definition of a large instance, p. 239; Claim 4.3.1 and its proof, p. 243.
