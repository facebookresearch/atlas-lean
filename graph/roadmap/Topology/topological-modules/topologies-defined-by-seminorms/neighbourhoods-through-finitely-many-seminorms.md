# Neighbourhoods through finitely many seminorms

Let $E$ be a vector space over a normed field, with a topology defined by a family $(p_i)_{i\in I}$ of seminorms. A subset $U$ is a neighbourhood of a point $x$ if and only if there are a finite set $J\subseteq I$ and a real $r>0$ such that $U$ contains every $y$ with $p_j(y-x)<r$ for all $j\in J$. For empty $J$ there is no constraint on $y$.

## Sources

Source: Mathlib, [`WithSeminorms.mem_nhds_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/WithSeminorms.lean#L391 "WithSeminorms.mem_nhds_iff").
