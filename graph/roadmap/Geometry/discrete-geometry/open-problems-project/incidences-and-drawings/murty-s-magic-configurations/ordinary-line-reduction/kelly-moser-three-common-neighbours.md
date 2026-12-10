# Incidences on a line neighbouring three points

Let $P$ be a finite set of points in $\mathbb{RP}^2$, not all on a single projective line. Write $S$ for the set of projective lines determined by pairs of distinct points of $P$. Suppose a line $s\in S$ is a neighbour of three distinct points $p_1,p_2,p_3\in P$. Every point of $P$ on $s$ lies on one of the three connecting lines $p_1p_2$, $p_2p_3$, $p_3p_1$. A line is a neighbour of $p$ if it contains a boundary edge of the component containing $p$ after removing all lines of $S$ that avoid $p$; if only one line avoids $p$, it is the only neighbour.

## Depends on

- [The residence and neighbours of a point](kelly-moser-residence-and-neighbours.md)

## Expansion

Link the noncollinearity and separation steps in Theorem 3.4. Its proof first notes that three points with a common neighbour cannot be collinear. For $\{i,j,k\}=\{1,2,3\}$, write $x_k=s\cap p_ip_j$. A point $q\in P\cap s$ different from all three $x_k$ lies on an open arc from $x_i$ to $x_j$ avoiding $x_k$ for some choice of $k$. The two connecting lines $qp_i$ and $qp_j$ then prevent $s$ from being a neighbour of $p_k$.

Derived here, not stated by the cited sources: in the affine chart with $s$ as line at infinity, any $q\in P\cap s$ gives a direction. If the three points are collinear, choose $q$ different from the direction of their line, which is possible since $s$ is a connecting line. The parallels through the two outer points in the direction $q$ confine the residence of the middle point to a strip. Its closure meets $s$ only at $q$, ruling out a boundary edge on $s$. For the noncollinear case, if $q$ differs from all the $x_k$, the three lines through the $p_i$ in direction $q$ are distinct and parallel. The two outer ones confine the middle point's residence to a strip in the same way.

## Sources

- L. M. Kelly and W. O. J. Moser, [*On the Number of Ordinary Lines Determined by $n$ Points*](https://doi.org/10.4153/CJM-1958-024-6), Canad. J. Math. 10 (1958), 210–219, §1 (p. 210), §2 (p. 211) and Theorem 3.4 (p. 213).
