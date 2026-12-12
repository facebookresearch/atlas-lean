# Primitive recursive many-one reducibility

For sets $A,B\subseteq\mathbb N$, write $A\leq_m^{\mathrm{pr}} B$ if there is a primitive recursive function $p:\mathbb N\to\mathbb N$ such that

$$
\forall x\in\mathbb N,\qquad x\in A\ \Longleftrightarrow\ p(x)\in B.
$$

The reducing function must be primitive recursive, not merely computable. Neither set is required to be computable. Write $A\equiv_m^{\mathrm{pr}} B$ when each reduces to the other. Primitive recursive functions are generated from zero, successor and projections by composition and primitive recursion.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, §1, opening definition.
- The mathlib Community, [`Nat.Primrec` and the arity convention at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L12-L31).
