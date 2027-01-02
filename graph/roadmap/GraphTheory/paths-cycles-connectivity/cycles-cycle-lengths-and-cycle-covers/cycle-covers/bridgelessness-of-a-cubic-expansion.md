# The cubic expansion of a bridgeless loopless multigraph is bridgeless

Let $G$ be a finite loopless multigraph and let $R$ be a rotation system of $G$. The cubic expansion of $(G,R)$ is finite and loopless, every vertex has degree three, and the expansion is bridgeless whenever $G$ is bridgeless.

## Expansion

- Formalize the statement.

## Depends on

- [Circuits and double covers of finite loopless multigraphs](loopless-multigraph-circuit-cover.md)
- [Rotation systems and cubic expansion of a loopless multigraph](rotation-systems-and-cubic-expansion.md)
- [Degree in an edge-indexed multigraph](../../eulerian-circuits/degree.md), for the degree as the number of edge objects incident with a vertex.

## Proof depends on

- A permutation that restricts to one cycle on a finite set carries any element of the set to any other by one of its powers (plain text; Mathlib, `Equiv.Perm.IsCycleOn.exists_pow_eq`); a fixed-point-free permutation satisfies $R^{-1}(h)\ne h$, and $R(k)=h$ exactly when $k=R^{-1}(h)$ (plain text; Mathlib, `Equiv.Perm.inv_eq_iff_eq`, `Equiv.Perm.eq_inv_iff_eq`).
- In a finite sequence whose first term lies in a set and whose last term does not, there is a first index whose term is outside the set, and the term before it lies in the set (plain text; Mathlib, `Nat.find_spec`, `Nat.find_min`).
- A bijection between two finite sets preserves cardinality, applied to $e\mapsto$ the spoke of $e$ from the cut of $U$ in $G$ to the cut of $W$ (plain text; Mathlib, `Finset.card_bij`).

## Sources

The [cubic expansion definition](rotation-systems-and-cubic-expansion.md) supplies the ring and spoke conventions.

The three conclusions are derived here.
