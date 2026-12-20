# Polynomial-time truth-table reduction

A language $A$ has a polynomial-time truth-table reduction to a language $B$ if two deterministic polynomial-time functions $g$ and $f$ have the following property. On each input $x$, the function $g$ produces the list of queries $(q_1,\ldots,q_m)$ before any oracle answers are known, and

$$
\mathbf{1}_A(x)=f(x,\mathbf{1}_B(q_1),\ldots,\mathbf{1}_B(q_m)).
$$

Here $\mathbf{1}_A$ and $\mathbf{1}_B$ are the membership bits of the two languages. The number of queries may depend on $x$.

## Depends on

- [Polynomial-time computable functions](../../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

None.

## Sources

- John M. Hitchcock and A. Pavan, [“On the NP-Completeness of the Minimum Circuit Size Problem”](https://doi.org/10.4230/LIPIcs.FSTTCS.2015.236), FSTTCS 2015, Definition 2.5.
