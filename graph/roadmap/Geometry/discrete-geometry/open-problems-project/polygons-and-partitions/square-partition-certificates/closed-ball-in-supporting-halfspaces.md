# A closed ball in supporting halfspaces

Let $P\subseteq\mathbb R^n$ be the intersection of finitely many closed halfspaces $a_i\cdot x\le b_i$, with $a_i\ne 0$. Fix a center $c\in\mathbb R^n$ and a radius $r\ge 0$. The closed ball $\bar B(c,r)$ is contained in $P$ if and only if

$$
a_i\cdot c+r\|a_i\|\le b_i
\qquad\text{for every }i.
$$

Equivalently, for each $i$ the slack $s_i=b_i-a_i\cdot c$ satisfies $s_i\ge 0$ and $s_i^2\ge r^2\|a_i\|^2$. The sign condition cannot be dropped when squaring the inequality.

## Depends on

## Proof depends on

- [Cauchy–Schwarz inequality](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Stephen Boyd and Lieven Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press (2004), §4.3.1, pp. 148–149, equations (4.30)–(4.31), “Chebyshev center of a polyhedron.” The squared version writes (4.31) as equivalent inequalities for two nonnegative sides.
