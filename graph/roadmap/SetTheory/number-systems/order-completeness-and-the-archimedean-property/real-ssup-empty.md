# The real supremum of the empty set in Mathlib

For the empty subset of $\mathbb R$, Mathlib's real supremum operation has the value

$$
\operatorname{sSup}_{\mathbb R}(\varnothing)=0.
$$

This is a convention for an operation defined on every subset of $\mathbb R$. It does not say that $0$ is a [least upper bound](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of the empty set in $\mathbb R$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [definition of the real supremum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean#L113-L120) and [`Real.sSup_empty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean#L166-L168).
