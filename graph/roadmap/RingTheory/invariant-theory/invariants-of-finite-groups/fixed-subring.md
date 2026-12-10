# The fixed subring of a group action

Suppose a finite group $G$ acts by automorphisms on a commutative ring $A$ with identity. Its *fixed subring*, denoted by $A^G$, has the operations of $A$ and underlying set

$$
\{x\in A : g(x)=x\text{ for all }g\in G\}.
$$

## Remarks

The [fixed-subring definition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Operations.lean#L95 "FixedPoints.subring") also applies to a monoid acting by unital endomorphisms on a ring that need not be commutative.

## Sources

- Martin Lorenz and Jawahar Pathak, *On Cohen–Macaulay Rings of Invariants*, Journal of Algebra 245 (2001), 247–264; page numbers here refer to the authors’ [arXiv version 1](https://arxiv.org/pdf/math/0012201v1), Notations and Conventions, p. 2.
