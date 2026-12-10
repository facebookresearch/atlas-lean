# Objective comparison under the split

No feasible point of the split linear program has a
larger objective value than $w$ exactly when no point of $\{x \mid Ax \le b\}$ has a larger
value of $c \cdot x$ than $u - v$.

This compares values only: `IsMaxOn f s w` does not say that `w` lies in `s`, so neither side
states that `w` or `u - v` is feasible. For feasible optimal solutions use
`isOptimal_splitFree_iff`.
