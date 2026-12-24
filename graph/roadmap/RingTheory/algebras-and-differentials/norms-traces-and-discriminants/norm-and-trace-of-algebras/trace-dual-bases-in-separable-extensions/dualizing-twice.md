# Taking the trace-dual basis twice recovers the original basis

Let $L/K$ be a finite separable field extension with $K$-basis $b$ indexed by a finite set $I$. Form $b^\vee$ using the trace form $(x,y)\mapsto\operatorname{Tr}_{L/K}(xy)$, and take the dual of $b^\vee$ using the same form. Then $(b^\vee)^\vee=b$ as bases with index set $I$: the vector at each index is recovered, without reordering.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.traceDual_traceDual](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L570 "Module.Basis.traceDual_traceDual").
