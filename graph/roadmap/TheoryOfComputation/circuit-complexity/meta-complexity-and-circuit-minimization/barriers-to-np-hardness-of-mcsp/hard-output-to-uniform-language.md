# From hard outputs with advice to one language in E

The last step of Hitchcock and Pavan’s proof of Theorem 4.3 passes from hard truth tables produced with logarithmic advice to a single language decidable in time $2^{O(m)}$ on $m$-bit inputs.

## Expansion

Give the uniform extraction argument used at this step. Its input is a polynomial-time procedure on a unary string of length $n$, with $O(\log n)$ bits of advice, whose output has circuit complexity greater than $n^{\delta}$ for infinitely many $n$, for a fixed $\delta>0$. Account for the advice and the change from $n$ to the language's input length $m$. The required output is one language in $\mathrm E$ with an exponential circuit lower bound at infinitely many lengths, not an advice-taking decider for that language.

## Depends on

- [Finite-alphabet TM2 with binary input and output](../../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Observation 2.8, p. 240; application after Claim 4.3.2 in the proof of Theorem 4.3, p. 244.
