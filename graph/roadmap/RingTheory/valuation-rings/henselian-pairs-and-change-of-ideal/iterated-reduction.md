# The iterated quotient isomorphism carries two reductions to one

Let $K\subseteq L$ be ideals in a commutative ring $B$ with identity. Write $L/K$ for the image of $L$ in $B/K$ and let $q_K$, $q_L$ and $q_{L/K}$ be the quotient maps by $K$, $L$ and $L/K$, respectively. Let

$$
\theta:(B/K)/(L/K)\xrightarrow{\sim} B/L
$$

be the canonical isomorphism of the [third isomorphism theorem](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/third-isomorphism-theorem-for-rings.md), taken from the iterated quotient to the single quotient. The following is an equality of ring homomorphisms from $B$ to $B/L$:

$$
\theta\circ q_{L/K}\circ q_K=q_L.
$$

This includes $K=L$ and $L=B$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DoubleQuot.quotQuotMk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L896-L898), [DoubleQuot.quotQuotEquivQuotOfLE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L953-L961) and [DoubleQuot.quotQuotEquivQuotOfLE_comp_quotQuotMk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L968-L971).
