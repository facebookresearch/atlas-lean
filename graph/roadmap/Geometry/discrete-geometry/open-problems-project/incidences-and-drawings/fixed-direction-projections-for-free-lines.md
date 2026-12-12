# Projected disks describe free lines in a fixed direction

Fix a unit vector $u\in\mathbb R^3$, and let $\pi_u$ be orthogonal projection onto $u^\perp$. For $p\in u^\perp$, write $\ell_p=p+\mathbb R u$. Every unoriented line parallel to $u$ is represented by its unique intersection $p$ with this plane. For a unit ball with center $c$,

$$
d(c,\ell_p)=\|\pi_u(c)-p\|.
$$

Thus $\ell_p$ avoids the interior of the ball if and only if $p$ is outside the **open** unit disk centered at $\pi_u(c)$, and $\ell_p$ is tangent precisely when $p$ is on the disk's boundary circle. For a finite family of balls, the offsets of free lines are the complement in $u^\perp$ of the union of those open disks.

## Depends on

- [Free lines and four-ball tangents among unit balls](free-lines-among-unit-balls.md), for the meanings of free and tangent.
- Orthogonal projection and the Euclidean inner product.

## Proof depends on

Write $c=\pi_u(c)+(c\cdot u)u$. The vectors $\pi_u(c)-p$ and $u$ are perpendicular, so

$$
\|c-(p+tu)\|^2=\|\pi_u(c)-p\|^2+(c\cdot u-t)^2.
$$

Minimizing over the real parameter $t$ proves the distance identity. The open-versus-closed distinction follows by comparing that distance to $1$.

## Sources

- P. K. Agarwal, B. Aronov, V. Koltun and M. Sharir, [*Lines Avoiding Unit Balls in Three Dimensions*](https://doi.org/10.1007/s00454-005-1166-2), *Discrete & Computational Geometry* 34 (2005), 231–250, §§1–2 (free lines and tangency surfaces). The formula above spells out those tests for a fixed direction.
