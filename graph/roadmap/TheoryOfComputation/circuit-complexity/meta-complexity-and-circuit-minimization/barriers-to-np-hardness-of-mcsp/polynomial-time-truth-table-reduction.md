# Polynomial-time truth-table reduction

Let $A$ and $B$ be languages of binary strings, and write $A(x)$ and $B(x)$ for their membership bits. A **polynomial-time truth-table reduction** from $A$ to $B$ consists of two deterministic polynomial-time functions $g$ and $f$. On each input $x$, the function $g$ produces a list of queries $q_1,\ldots,q_m$ before any answer is known. The function $f$ combines the answers with the original input:

$$
A(x)=f\bigl(x,B(q_1),\ldots,B(q_m)\bigr).
$$

The number $m$ may depend on $x$.

## Depends on

- [Finite-alphabet TM2 with binary input and output](../../../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

None.

## Sources

- J. M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Definition 2.5, p. 240.
