# Restriction to integral closures respects composition

Let $A$ be a commutative ring with identity mapping to a field $K$. For each of three extension fields $L_1,L_2,L_3$ of $K$, let $B_i$ be a commutative $A$-algebra embedded in $L_i$ with image exactly the elements integral over $A$. The structural maps from $A$ into each $L_i$ through $K$ and through $B_i$ agree.

If $f:L_1\to L_2$ and $g:L_2\to L_3$ are $K$-algebra maps, write $r(f)$ and $r(g)$ for their induced maps of the integral closures. As $A$-algebra maps $B_1\to B_3$,

$$r(g\circ f)=r(g)\circ r(f).$$

No fraction-field or algebraicity hypothesis is required for this compatibility.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [galRestrict'_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean#L71 "galRestrict'_comp").
