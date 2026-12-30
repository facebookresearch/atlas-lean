# The joint spectral radius threshold at one is undecidable

Let $d\ge1$ be an integer, and let $A$ and $B$ be $d\times d$ matrices with nonnegative rational entries. For a $d\times d$ matrix $C$, write $\lVert C\rVert_{\max}=\max_{1\le i,j\le d}|C_{ij}|$. Define the joint spectral radius of the pair by

$$
\rho(A,B)=\lim_{n\to\infty}\left(\max_{M_1,\ldots,M_n\in\{A,B\}}\lVert M_1\cdots M_n\rVert_{\max}\right)^{1/n},
$$

where $n$ ranges over the positive integers and the product is ordinary matrix multiplication.

There is no algorithm that, on every input consisting of $d$ and the entries of $A$ and $B$ encoded as integer numerators and positive integer denominators, halts and correctly decides whether $\rho(A,B)\le1$.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Vuong Bui, "Growth of bilinear maps III: Decidability", [arXiv:2201.09850v3](https://arxiv.org/abs/2201.09850v3), Section 2, definition of joint spectral radius and the threshold theorem invoked at the start of the proof of Theorem 1 (reference [12], Theorem 2).
