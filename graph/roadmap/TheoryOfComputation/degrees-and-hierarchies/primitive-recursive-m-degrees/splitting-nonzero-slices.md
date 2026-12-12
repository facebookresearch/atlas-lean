# Effective splitting of a non-primitive-recursive slice

Fix a super pr-sparse set $A$ and an effective list $(X_e)_{e\in\mathbb N}$ of the primitive recursive sets as in its slice presentation. There is a total function $F$ computable with the halting problem as oracle such that $X_{F(e)}\subseteq X_e$ and, whenever $A\cap X_e$ is not primitive recursive, neither of the sets

$$
A\cap X_{F(e)},\qquad A\cap(X_e\setminus X_{F(e)})
$$

is primitive recursive. The non-primitivity conclusions are conditional; they are not imposed at a zero index.

## Proof sketch

For each unary primitive recursive function $p_i$, the construction seeks a disagreement with $p_i$ on each side of the split. While looking for a witness it first copies $X_e$ and, when a second witness is needed, holds the other part of the cut in reserve. If $A\cap X_e$ is not primitive recursive, it differs from each $p_i$ on infinitely many inputs and the searches succeed.

## Depends on

- [A Boolean presentation by primitive recursive slices](slice-presentation.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, Lemma 3.7, specifically the construction of $Y=X_{F(e)}$, the requirements and the verification.
