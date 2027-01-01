# A limsup bound under countable intersections

Let $F$ be a filter on a type $I$, closed under countable intersections of its members. For functions $u,v:I\to[0,\infty]$, with extended nonnegative real values, $\limsup_F(u+v)\le \limsup_F u+\limsup_F v$. The sum on the left is pointwise. For $w:I\to[0,\infty]$, its filter limsup is the infimum of those $b\in[0,\infty]$ for which $\{i\in I:w(i)\le b\}$ belongs to $F$.

## Sources

Source: Mathlib, [`ENNReal.limsup_add_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/ENNReal.lean#L231 "ENNReal.limsup_add_le").
