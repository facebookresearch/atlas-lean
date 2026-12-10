# Dual cones in real Hilbert spaces

For any subset $S$ of a real Hilbert space $H$, its dual cone $S^*$ is the closed convex cone of all $y\in H$ for which $\langle x,y\rangle\ge 0$ for every $x\in S$. It always contains the origin.

## Idea

Each nonzero $x\in S$ imposes one half-space constraint on $y$. Adding points to $S$ adds constraints, so the dual can only shrink. Read the same inequality the other way round: a nonzero $y\in S^*$ gives a half-space containing $S$. When $S$ is a closed convex cone containing $0$, such a half-space can exclude any chosen point outside $S$.

## Statements

- [The dual cone of a set](dual-cone-of-a-set.md)
- [The dual cone of a singleton](dual-cone-of-a-singleton.md)
- [Dual cones reverse inclusion](dual-cones-reverse-inclusion.md)
- [The dual cone of a union](dual-cone-of-a-union.md)
- [Separating a point from a closed convex cone](separation-from-a-closed-convex-cone.md)

## Sources

- Stephen Boyd and Lieven Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press, 2004, §2.6.1, equation (2.19) and figure 2.22 (the Euclidean cone case).
