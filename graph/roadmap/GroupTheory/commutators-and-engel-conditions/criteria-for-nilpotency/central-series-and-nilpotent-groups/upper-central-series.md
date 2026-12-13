# Upper central series

Let $G$ be a group. The *upper* (or *ascending*) *central series* of $G$ is the sequence of subgroups $Z_0(G) \le Z_1(G) \le Z_2(G) \le \cdots$ defined by $Z_0(G) = 1$ and

$$
Z_{n+1}(G) = \{x \in G : [x, y] \in Z_n(G) \text{ for all } y \in G\},
$$

with commutators $[x, y] = x y x^{-1} y^{-1}$.

Not part of the definition: each $Z_n(G)$ is a characteristic subgroup of $G$, $Z_1(G)$ is the center $Z(G)$, and $Z_{n+1}(G)$ is the inverse image of the center of $G / Z_n(G)$ under the quotient map.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Nilpotent groups", p. 93.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.upperCentralSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L176 "Subgroup.upperCentralSeries").
