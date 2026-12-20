# Hemicontinuity of set-valued maps

Let $F$ assign a subset of a topological space $Y$ to each point of another topological space $X$. Then $F$ is upper hemicontinuous if and only if $\{x\in X:F(x)\subseteq U\}$ is open in $X$ for every open $U\subseteq Y$. The values may be empty, and neither compactness of the values nor separation of the spaces is required.

## Idea

An open set containing all the possible values at a point must still contain them at nearby points. This is a containment test, unlike lower hemicontinuity, which asks that an open set meeting the values should continue to meet them nearby.

## Statements

- [The open-containment test for upper hemicontinuity (`upperHemicontinuous_iff_isOpen_preimage_Iic`)](upper-hemicontinuity-by-open-containment.md)
- [Berge's maximum theorem: continuity of the value function](berge-maximum-continuous-value.md) — Uses upper and lower hemicontinuity of nonempty compact feasible sets to obtain continuity of the maximum value.
- [Berge's maximum theorem: upper hemicontinuity of the maximizers](berge-maximum-upper-hemicontinuous-argma.md) — Gives a new upper hemicontinuous correspondence by retaining just the feasible points attaining the maximum.
