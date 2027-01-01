# At most four n lines of a planar set lie on one regulus

For $p, q \in \mathbb R^2$ let $L_{pq} \subset \mathbb R^3$ be the [line of the rotations that carry $p$ to $q$](rotations-between-points-as-lines-in-space.md); call $p$ its first point. Let $\mathcal R$ be a [regulus](../../../../part-04/lines-in-three-dimensional-euclidean-space/regulus.md).

1. The lines contained in $\mathcal R$ belong to two families such that for each family one of the following holds: all lines $L_{pq}$ in the family have the same first point; or for every $p \in \mathbb R^2$ at most two lines of the family have the first point $p$.
2. Let $P \subset \mathbb R^2$ be a set of $n \ge 1$ points and $\mathfrak L = \{L_{pq} : p, q \in P\}$. Then at most $4n$ lines of $\mathfrak L$ are contained in $\mathcal R$.

## Depends on

- [Rotations that carry one point to another form a line in space](rotations-between-points-as-lines-in-space.md)
- [Reguli in three-dimensional incidence geometry](../../../../part-04/lines-in-three-dimensional-euclidean-space/regulus.md)

## Proof depends on

- [Rotations that carry one point to another form a line in space](rotations-between-points-as-lines-in-space.md), for the formula for $L_{pq}$
- [The lines contained in a regulus](../../../../part-04/lines-in-three-dimensional-euclidean-space/lines-contained-in-a-regulus.md), for the two families and their Plücker coordinates
- [The Plücker map is injective](../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/injectivity-of-the-plucker-map/plucker-map-injective.md), so that proportional Plücker coordinates give the same line
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for the zeros of a binary quadratic form

## Expansion

The two families of lines on a regulus and their Plücker coordinates have a page, listed above. The rest of the proof is short: the first point of a line is $p$ exactly if two linear equations hold between its Plücker coordinates. It remains to find the place of the bound in the paper of Guth and Katz.

## Sources

- L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, *Annals of Mathematics* 181 (2015), 155–190, <https://doi.org/10.4007/annals.2015.181.1.2>, in the numbering of arXiv:1011.4105v3, §2 (not read; unverified), for the use of a bound of this kind.

The form given here, with the constant $4$, and its proof are derived here.
