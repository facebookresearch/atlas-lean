# Finite-dual discrete Cauchy–Riemann equations

Let $M$ be the interior dual of a Temperleyan polyomino of mesh $\varepsilon>0$. For a site $\varepsilon(x+iy)$ with $x,y\in\mathbb Z$, the classes $W_0,W_1,B_0,B_1$ have coordinate parities $(0,0),(1,1),(1,0),(0,1)$, respectively. Extend real functions $f$ on $B_0\cap M$ and $g$ on $B_1\cap M$ by zero to the rest of the lattice, so missing neighbors in either black class contribute zero. For either extended function $h$, write $\partial_x h(u)=h(u+\varepsilon)-h(u-\varepsilon)$ and $\partial_y h(u)=h(u+i\varepsilon)-h(u-i\varepsilon)$. The pair $(f,g)$ satisfies the finite-dual discrete Cauchy–Riemann equation at a white vertex $u\in M$ if

$$
\begin{cases}
\partial_x f(u)=\partial_y g(u), & u\in W_0,\\
\partial_y f(u)=-\partial_x g(u), & u\in W_1.
\end{cases}
$$

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)

## Proof depends on

None.

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, §2.1 for the parity classes, §3.1, Eqs. (1)–(2) and the finite-subgraph restriction, pp. 7–8, and §5.3, p. 14 for mesh scaling.
