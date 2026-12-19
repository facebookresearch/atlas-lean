# Lists left unchanged by destuttering

For a decidable binary relation $R$, destuttering leaves the empty list empty. On a nonempty list it keeps the first entry, then scans from left to right, keeping an entry $b$ exactly when $R(a,b)$ holds for the last entry $a$ kept. The result equals the original list exactly when $R(x,y)$ holds for every adjacent pair $x,y$ in the original list, in that order.

## Sources

- Mathlib, [`List.destutter_eq_self_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Destutter.lean#L148 "List.destutter_eq_self_iff").
