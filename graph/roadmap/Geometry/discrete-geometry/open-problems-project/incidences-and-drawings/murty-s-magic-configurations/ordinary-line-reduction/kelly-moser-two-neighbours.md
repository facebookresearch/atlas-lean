# Two neighbours force a near-pencil

Let $P$ be a finite set of points in $\mathbb{RP}^2$, not all on a single projective line. Write $S$ for the set of projective lines determined by pairs of distinct points of $P$. If $p\in P$ has exactly two neighbours, then $S$ is a near-pencil. A line is a neighbour of $p$ if it contains a boundary edge of the component containing $p$ after removing all lines of $S$ that avoid $p$; if only one line avoids $p$, it is the only neighbour. Here a near-pencil is a set of $n=|P|$ lines with exactly $n-1$ of them through one point.

## Depends on

- [The residence and neighbours of a point](kelly-moser-residence-and-neighbours.md)
- [Near-pencils of projective lines](kelly-moser-near-pencil.md)

## Expansion

Link the arrangement fact used in Theorem 2.2: two neighbours imply that the connecting lines avoiding $p$ form a pencil, meaning that they all pass through one point $q$. If $r$ and $t$ are points of $P$ other than $q$ on different lines of this pencil, their join does not contain $q$, so it passes through $p$.

Derived here, not stated by the cited sources: the uniqueness in this argument is for a connecting line through $p$ **that avoids $q$**. Every point of $P$ other than $p$ or $q$ is on some line avoiding $p$: choose another point not on its join with $p$. Such points on different lines of the pencil determine a single line through $p$, since fixing a point off $q$ on one of the lines forces all points off $q$ on other lines to lie on that join. Applying the same argument with a point from a second pencil line covers the first line as well. Each pencil line therefore contains just one point of $P$ off $q$, which forces $q\in P$ because each line is a connecting line. Thus all points of $P$ other than $q$ lie on one line $\ell$ through $p$. The pencil consists of the $n-2$ joins from $q$ to the points of $P\cap\ell$ other than $p$; together with $qp$ these are the $n-1$ lines of $S$ through $q$, and $\ell$ is the one remaining connecting line.

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §1 (p. 210), §2 and Theorem 2.2 (p. 211).
