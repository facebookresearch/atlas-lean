# Extending a well-founded relation to a well-order

For any well-founded relation $r$ on a type $A$, there is a strict well-order $s$ on $A$ containing $r$: whenever $r(a,b)$ holds, so does $s(a,b)$.

## Sources

- Mathlib, [`WellFounded.exists_well_order_ge`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Extension/Well.lean#L70 "WellFounded.exists_well_order_ge").
