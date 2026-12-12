# The six-cone Theta graph

Let $P$ be a finite set of distinct points in the plane. Use the positive horizontal axis as the first ray, and the rays obtained from it by counterclockwise rotations through multiples of $\pi/3$. The $j$th cone $C_{\Theta j}$, $1\le j\le 6$, is the region between the $(j-1)$st and $j$th rays, including its clockwise bounding ray and excluding its counterclockwise one. For $a\in P$, write $C_{\Theta j}(a)$ for the translate of $C_{\Theta j}$ with apex $a$. For distinct $a,b\in P$, write $C_\Theta(a,b)$ for the cone $C_{\Theta j}(a)$ that contains $b$, and let $T(a,b)$ be the open equilateral triangle with two sides on the bounding rays of $C_\Theta(a,b)$ and the third side through $b$.

The six-cone Theta graph $\Theta_6(P)$ has, for each $a\in P$ and each cone $C_{\Theta j}(a)$ that contains a point of $P\setminus\{a\}$, one arc from $a$ to a point $b\in P\cap C_{\Theta j}(a)$ that minimizes the distance from $a$ to the orthogonal projection of $b$ on the bisector of the cone. A tie for this distance goes to a point with smaller Euclidean distance $|ab|$, and any remaining tie is broken arbitrarily. Paths in $\Theta_6(P)$ ignore the direction of the arcs, and the length of a path is the sum of the Euclidean lengths of its edges. If $a\to b$ is an arc of $\Theta_6(P)$, the open triangle $T(a,b)$ contains no point of $P$.

## Depends on

Euclidean distance, translated angular cones with a fixed horizontal start ray, and orthogonal projection on the bisector of a cone.

## Proof depends on

This is a definition.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §1 (definition of the Theta graph and the nearest neighbour in a cone), §1.1 (half-open cones and the triangle $T(a,b)$) and §3, proof of Theorem 7 (emptiness of $T(a,b)$ for an arc $ab\in\Theta_6$).
