# Split linear program

Given an objective $c \in \mathbb{R}^m$ and a polyhedron
$\{x \in \mathbb{R}^m \mid Ax \le b\}$ in free variables, the split linear program has $2m$
nonnegative variables $(u, v)$, objective $c \cdot u - c \cdot v$ and constraints
$Au - Av \le b$; it encodes the free problem through the substitution $x = u - v$.
