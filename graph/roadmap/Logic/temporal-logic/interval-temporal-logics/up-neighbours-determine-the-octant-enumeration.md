# The up-neighbour properties determine the enumeration of the octant grid

List the points $(x, y)$ of $\mathbb N \times \mathbb N$ with $x \le y$ line by line: first $(0, 0)$, and then, for $y = 1, 2, 3, \dots$ in turn, the points $(0, y), (1, y), \dots, (y, y)$ of line $y$. Counting from $0$, the point $(x, y)$ is listed at position

$$
e(x, y) = \frac{y(y + 1)}{2} + x .
$$

Call $e(x, x)$ a *diagonal* position, and call $e(x, y + 1)$ the *up-neighbour* of the position $e(x, y)$.

Let $D \subseteq \mathbb N$ and $u : \mathbb N \to \mathbb N$ satisfy, for all $n \in \mathbb N$:

1. $0 \in D$ and $u(0) = 1$;
2. if $n \in D$, then $u(n) + 1 \in D$;
3. if $n = u(m)$ for some $m \in \mathbb N$, then $n \notin D$;
4. if $n \notin D$, then $u(n + 1) = u(n) + 1$;
5. if $n \in D$, then $u(n + 1) = u(n) + 2$.

Then $D$ is the set of diagonal positions, $D = \{y(y + 3)/2 \mid y \in \mathbb N\}$, and $u$ sends each position to its up-neighbour: $u(e(x, y)) = e(x, y + 1)$ for all $x \le y$.

The set $D$ and the map $u$ stand for the positions on the diagonal and for the up-neighbour map in the source's properties (a.1)–(a.5) of an enumeration, here for an infinite enumeration.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: §4.1, the enumeration of Fig. 7 (p. 14); proof of Theorem 4.3, properties (a.1)–(a.5) and Claim 4.6 with its proof (pp. 22–23).
