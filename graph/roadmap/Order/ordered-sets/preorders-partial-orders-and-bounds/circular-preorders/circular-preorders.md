# Circular preorders

On a type $X$, a circular preorder has ternary relations $B$ and $S$ for weak and strict circular betweenness. For all $a,b,c,d\in X$, $B(a,a,a)$ holds, $B(a,b,c)$ implies $B(b,c,a)$, and $S(a,b,c)$ means exactly $B(a,b,c)$ and not $B(c,b,a)$. Finally, $S(a,b,c)$ and $S(b,d,c)$ together imply $S(a,d,c)$.

## Sources

- Mathlib, [`CircularPreorder`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Circular.lean#L118 "CircularPreorder").
