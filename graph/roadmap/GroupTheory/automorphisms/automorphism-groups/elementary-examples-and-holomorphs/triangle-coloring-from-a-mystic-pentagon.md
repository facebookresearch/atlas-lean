# Triangle coloring from a mystic pentagon

**Definition (Howard–Millson–Snowden–Vakil, §1.2).** Let $Y=\{1,2,3,4,5\}$ and $X=Y\cup\{6\}$. Choose an edge coloring representing a mystic pentagon on $Y$. Color each triangle $T$, a three-element subset of $X$, by the following rule:

- If $6\in T$, use the color of the edge $T\setminus\{6\}$.
- If $6\notin T$, use the opposite of the color of the edge $Y\setminus T$.

## Depends on

- [Mystic pentagons](mystic-pentagons.md)

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of S₆, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.2.
