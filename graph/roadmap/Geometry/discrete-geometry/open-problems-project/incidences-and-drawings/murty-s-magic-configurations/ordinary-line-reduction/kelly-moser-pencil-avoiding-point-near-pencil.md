# A pencil of connecting lines avoiding a point forces a near-pencil

Let $P$ be a finite set in the [real projective plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-plane-over-a-field.md),
not all on one line, and set $n=|P|$. Let $S$ be the set of connecting lines,
meaning the unique projective lines through pairs of distinct points of $P$.
Fix $p\in P$. Suppose at least two lines in $S$ avoid $p$, and that all the
lines in $S$ avoiding $p$ pass through one common point $q$.

Then $q\in P$, and the points of $P\setminus\{q\}$ all lie on the unique
line in $S$ through $p$. In particular, $S$ is a near-pencil: it contains
$n$ lines, exactly $n-1$ of which pass through $q$.

## Depends on

- [The projective plane over a field](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/projective-plane-over-a-field.md), with field $\mathbb R$
- [Near-pencils of projective lines](kelly-moser-near-pencil.md)

## Proof depends on

None beyond the incidence axioms of a [projective plane](../../../../../affine-and-projective-geometry/projective-spaces-and-incidence/synthetic-projective-plane.md): two distinct points determine a unique line, and two distinct lines meet at a unique point.

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §2, p. 211: the proof of Theorem 2.2 from “Let $q$ be the vertex of this pencil” onward, and the preceding observation that $n-1$ collinear points give a near-pencil.
