# The six-cone Theta graph

Let $P$ be a finite set of distinct points in the plane. For $1\le j\le 6$ let the cone $C_{\Theta j}$ be the set of points $r(\cos\varphi,\sin\varphi)$ with $r\ge0$ and $(j-1)\pi/3\le\varphi<j\pi/3$. So $C_{\Theta1}$ lies between the positive horizontal axis and the ray at angle $\pi/3$, the cones follow one another counterclockwise from the positive horizontal axis, and each cone includes its clockwise bounding ray and excludes its counterclockwise one. For $a\in P$, write $C_{\Theta j}(a)$ for the translate of $C_{\Theta j}$ with apex $a$. For distinct $a,b\in P$, write $C_\Theta(a,b)$ for the cone $C_{\Theta j}(a)$ that contains $b$, and let $T(a,b)$ be the open equilateral triangle with two sides on the bounding rays of $C_\Theta(a,b)$ and the third side through $b$.

The six-cone Theta graph $\Theta_6(P)$ has, for each $a\in P$ and each cone $C_{\Theta j}(a)$ that contains a point of $P\setminus\{a\}$, one arc from $a$ to a point $b\in P\cap C_{\Theta j}(a)$ that minimizes the distance from $a$ to the orthogonal projection of $b$ on the bisector of the cone. A tie for this distance goes to a point with smaller Euclidean distance $|ab|$, and any remaining tie is broken arbitrarily. Paths in $\Theta_6(P)$ ignore the direction of the arcs, and the length of a path is the sum of the Euclidean lengths of its edges.

## Depends on

Euclidean distance, translated angular cones with a fixed horizontal start ray, and orthogonal projection on the bisector of a cone.

## Proof depends on

This is a definition.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §1 (definition of the Theta graph and the nearest neighbour in a cone), §1.1, p. 3 (half-open cones and the triangle $T(a,b)$): "Starting from the positive $x$-axis, the cones encountered in counter-clockwise order are $C_{\Theta 1},C_{\Theta 2},\ldots,C_{\Theta 6}$ in the case of $\Theta_6$" and "Each cone $C$ is half-open and half-closed in the sense that it includes the ray clockwise from $C$ bounding $C$, but excludes the ray counter-clockwise from $C$ bounding $C$."
