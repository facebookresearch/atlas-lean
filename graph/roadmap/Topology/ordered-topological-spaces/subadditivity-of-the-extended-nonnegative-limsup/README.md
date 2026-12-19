# Subadditivity of the extended nonnegative limsup

Let $F$ be a filter on a type $I$, closed under countable intersections of its members. For functions $u,v:I\to[0,\infty]$, with extended nonnegative real values, $\limsup_F(u+v)\le \limsup_F u+\limsup_F v$. The sum on the left is pointwise. For $w:I\to[0,\infty]$, its filter limsup is the infimum of those $b\in[0,\infty]$ for which $\{i\in I:w(i)\le b\}$ belongs to $F$.

## Idea

For this filter, each function is eventually at most its own limsup. Intersect the two sets on which these bounds hold and add the inequalities there. The resulting sum is an eventual upper bound for the pointwise sum.

## Statements

- [A limsup bound under countable intersections (`ENNReal.limsup_add_le`)](a-limsup-bound-under-countable-intersections.md)
