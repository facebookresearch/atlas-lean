# Edmonds–Giles theorem

If $A x \le b$ is a totally dual integral system with $b$ integral, then every extreme point of the polyhedron $\{x : A x \le b\}$ is integral. The matrix $A$ may be any real matrix; the classical statement, for rational $A$, is the special case. Rationality is not needed in the proof: at a vertex $x$ the tight rows span the objective space, so rounding up a large multiple of their sum gives an integral objective $c$ that, like $c + e_j$, is a nonnegative combination of them. Both are maximised at $x$, so total dual integrality makes $x_j = (c + e_j)^\top x - c^\top x$ an integer. Goemans states the conclusion as "$\{A x \le b\}$ is integral, i.e. all its extreme points are integral"; for a polyhedron without vertices the statement is vacuous.

## Sources

- M. X. Goemans, *Advanced Combinatorial Optimization*, MIT 18.438, Lecture 6 (2009), <https://math.mit.edu/~goemans/18438F09/lec6.pdf>, Theorem 2 (proof at the end of the lecture), for rational $A$.
- J. Edmonds and R. Giles, *A min-max relation for submodular functions on graphs*, Ann. Discrete Math. 1 (1977), 185–204.
