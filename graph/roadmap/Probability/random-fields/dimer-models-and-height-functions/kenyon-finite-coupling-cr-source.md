# The source in the finite coupling-column equations

Let $M$ be the interior dual of a finite Temperleyan polyomino of mesh $\varepsilon>0$ admitting a domino tiling. Let $K$ be the symmetric weighted adjacency matrix with weights $1,i,-1,-i$ from a white vertex to its east, north, west and south neighbors, respectively, and zero entries for nonedges. Write $C(v,w)=(K^{-1})_{w,v}$. For all vertices $s,t$ of $M$, one has $C(s,t)=C(t,s)$, with $C(s,t)=0$ if $s$ and $t$ have the same checkerboard color. For $j\in\{0,1\}$ and $v\in W_j\cap M$, the function $F(w)=(-i)^j C(v,w)$ vanishes on white vertices, is real on $B_0\cap M$, and is purely imaginary on $B_1\cap M$. Let $f$ and $g$ be its real and imaginary parts on those respective classes, using the finite-dual zero extensions. With $\delta_v(u)$ equal to one at $v$ and zero elsewhere, the coupling column satisfies

$$
\begin{cases}
\partial_x f(u)-\partial_y g(u)=\delta_v(u), & u\in W_0\cap M,\\
\partial_y f(u)+\partial_x g(u)=-\delta_v(u), & u\in W_1\cap M.
\end{cases}
$$

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)
- [Finite-dual discrete Cauchy–Riemann equations](kenyon-finite-dual-cr-equations.md)

## Proof depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, §4, Lemma 8 and the inverse identity immediately preceding it, p. 10; §3.1, Eqs. (1)–(2), and §3.3 for the signed weights.
