# Holley–Preston comparison for point processes

Let $P$ and $P'$ be laws of simple finite point configurations in a bounded
Borel set $D\subset\mathbb R^2$, with Papangelou conditional intensities
$\lambda$ and $\lambda'$, respectively. For $P$ this means that for every
nonnegative measurable $f$,

$$
\mathbb E_P\sum_{x\in X} f(x,X\setminus\{x\})
=\int_D \mathbb E_P[\lambda(x\mid X) f(x,X)]\,dx,
$$

and likewise for $P'$. Suppose the intensities satisfy

$$
\lambda(x\mid X)\le \lambda'(x\mid X')
\quad\text{whenever } X\subseteq X'\subseteq D,\quad x\in D\setminus(X'\setminus X),
$$

for all finite configurations $X,X'$ in $D$. Then $P$ is stochastically
dominated by $P'$: $\mathbb E_P F\le\mathbb E_{P'}F$ for every bounded
measurable function $F$ increasing under inclusion.

## Depends on

- [Papangelou conditional intensity](../../../Probability/point-processes/palm-calculus-and-point-processes/georgii-nguyen-zessin-equation.md): the integral identity on a bounded window.

## Sources

- H.-O. Georgii, [*Phase transition and percolation in Gibbsian particle models*](https://arxiv.org/pdf/math/9910005v1), survey (1999), p. 4 (stochastic order) and §3, p. 13, (13) and Proposition 3.2 (comparison assertion).
