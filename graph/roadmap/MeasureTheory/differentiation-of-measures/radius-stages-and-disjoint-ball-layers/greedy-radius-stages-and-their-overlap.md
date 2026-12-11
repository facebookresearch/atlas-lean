# Greedy radius stages and their overlap

Let $A\subset\mathbb R^n$ be nonempty and bounded, $n\ge1$. Assign to each $x\in A$ one closed Euclidean ball $C(x,r_x)=\{z:|z-x|\le r_x\}$ with $r_x>0$ and $\sup_{x\in A}r_x<\infty$. At the start of stage $j$, let $M_j$ be the supremum of the radii at the centers still uncovered. Select a ball at any uncovered center of radius at least $M_j/2$ until no such center remains. Stop if all of $A$ is covered; otherwise start a new stage.

Each stage is finite. Its selected radii lie in $[M_j/2,M_j]$, and $M_{j+1}\le M_j/2$ whenever there is a next stage. The selected closed balls cover $A$. Two balls selected in different stages each exclude the other's center. For every point $z\in\mathbb R^n$:

- At most $16^n$ selected balls **from one stage** contain $z$.
- At most $N_n$ stages have a selected ball containing $z$, where $N_n$ is a dimension bound for the size of a finite family of closed balls with a common point and with no center in any other ball.

Thus $16^n N_n$ bounds the multiplicity, the number of selected balls containing any one point. No assertion of optimality is made.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof sketch

Within a stage any later center is outside the earlier closed ball, so their distance exceeds $M_j/2$. The open balls of radius $M_j/4$ around the selected centers are disjoint and lie in a bounded ball because $A$ is bounded. They have the same positive volume, so the stage terminates. All remaining radii are then below the cutoff, giving the bound for $M_{j+1}$. If infinitely many stages occur, a center left uncovered throughout would have $0<r_x\le M_j$ for every $j$, although $M_j\le 2^{1-j}M_1$. Between stages the earlier radius is at least the later radius; exclusion of the later center therefore implies exclusion in both directions.

Fix $z$ and a stage $j$. For each selected ball containing $z$, take the open ball of one quarter its radius about its center. These smaller balls are disjoint by the stage separation; each has radius at least $M_j/8$, and each lies inside $B(z,2M_j)$. Comparing the sum of their volumes with the containing volume gives the bound $(2M_j/(M_j/8))^n=16^n$. For any finite set of stages contributing at $z$, take one such ball per stage. They have the common point $z$ and exclude each other's centers, so their number is at most $N_n$.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): a ball of radius $r$ has volume proportional to $r^n$.
- [Finite additivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): sum the volumes of a finite selection of the disjoint subballs.

## Expansion

Supply the common-point bound $N_n$ of Lemma 4.5 (pp. 89–90) for mutually center-excluding closed balls. The within-stage volume argument and the cross-stage exclusion play different roles.

## Sources

- Juha Kinnunen, *Real Analysis* (Aalto University, 2026), [§4.1, proof of Theorem 4.2, finite stages and (4.8)–(4.10), pp. 90–91](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=93); [coverage of the centers and the multiplicity estimate, p. 92](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=95).
