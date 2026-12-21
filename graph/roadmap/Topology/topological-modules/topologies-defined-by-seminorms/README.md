# Topologies defined by seminorms

Let $E$ be a vector space over a normed field, with a topology defined by a family $(p_i)_{i\in I}$ of seminorms. A subset $U$ is a neighbourhood of a point $x$ if and only if there are a finite set $J\subseteq I$ and a real $r>0$ such that $U$ contains every $y$ with $p_j(y-x)<r$ for all $j\in J$. For empty $J$ there is no constraint on $y$.

## Idea

An individual seminorm may miss an entire direction. Finite intersections let a neighbourhood test several directions at once without requiring a maximum over the whole indexing family.

## Statements

- [Neighbourhoods through finitely many seminorms (`WithSeminorms.mem_nhds_iff`)](neighbourhoods-through-finitely-many-seminorms.md)
