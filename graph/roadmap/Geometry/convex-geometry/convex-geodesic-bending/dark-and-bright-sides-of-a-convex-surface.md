# Dark and bright sides of a convex surface

Let $\Sigma = \partial K$ be a [convex surface](convex-surfaces-and-their-convergence.md) in $\mathbb R^3$ and $p \in \Sigma$.

- For a point $z \ne p$ of $\mathbb R^3$, $p$ is on the *dark side* of $\Sigma$ from $z$ when none of the points $p + t\,(p - z)$ with $t > 0$ is interior to $K$, and on the *bright side* from $z$ when none of these points with $t < 0$ is interior to $K$.
- For a unit vector $u$, $p$ is on the *dark side* of $\Sigma$ for $u$ when none of the points $p + t\,u$ with $t > 0$ is interior to $K$, and on the *bright side* for $u$ when none of these points with $t < 0$ is interior to $K$.

The *horizon* $\omega_z$ of $z$ (respectively $\omega_u$ of $u$) is the set of points of $\Sigma$ that lie on both the dark and the bright side from $z$ (respectively for $u$). A curve is on one of the sides when each of its points is.

The page reads the points inside $\Sigma$ in the source as the interior points of $K$.

## Remarks

The source's claims beyond the statement above (§3, pp. 4–5), stated there without proof. The sides for $u$ are the limits of the sides from $z$ as $z$ moves off to infinity along a ray with direction $-u$. For $z$ in the interior of $K$, all of $\Sigma$ is on the dark side from $z$, so the horizon of $z$ is empty. For smooth $\Sigma$ with outer unit normal $\nu_p$ at $p$, the point $p$ is on the dark side from $z$ exactly when $\langle p - z, \nu_p \rangle \ge 0$ and on the bright side exactly when $\langle p - z, \nu_p \rangle \le 0$; for $u$ the two conditions read $\langle \nu_p, u \rangle \ge 0$ and $\langle \nu_p, u \rangle \le 0$. For closed strongly convex $\Sigma$, the horizon $\omega_u$ is a smooth closed curve, and so is $\omega_z$ when $z$ is outside $K$, while it is empty when $z$ is inside.

## Depends on

- [Convex surfaces and their convergence](convex-surfaces-and-their-convergence.md)

## Proof depends on

None.

## Sources

- N. Lebedeva and A. Petrunin, *On the total curvature of minimizing geodesics on convex surfaces*, St. Petersburg Math. J. 29 (2018), no. 1, 139–153, doi:[10.1090/spmj/1485](https://doi.org/10.1090/spmj/1485) (not read; unverified); read in arXiv:1511.07911v3, whose numbering and pages are used, <https://arxiv.org/abs/1511.07911v3>: §3, the dark and bright sides and the horizon from a point and for a unit vector, pp. 4–5.
