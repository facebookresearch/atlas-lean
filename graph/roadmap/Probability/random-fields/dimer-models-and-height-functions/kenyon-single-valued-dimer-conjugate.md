# Single-valued conjugate of the coupling dipole

Let $P$ be a finite Temperleyan polyomino of mesh $\varepsilon>0$ admitting a domino tiling. Its interior dual $M$ has the square centers as vertices, with edges between centers of squares sharing a side. For a lattice site $\varepsilon(x+iy)$ with $x,y\in\mathbb Z$, let $W_0,W_1,B_0,B_1$ be the classes of coordinate parities $(0,0),(1,1),(1,0),(0,1)$, respectively. Let $K$ be the symmetric signed Kasteleyn matrix on $M$: the weights from a white vertex to its east, north, west and south neighbors are $1,i,-1,-i$, respectively, and entries for nonedges are zero. Write $C(v,w)=(K^{-1})_{w,v}$. For $j\in\{0,1\}$ and $v\in W_j\cap M$, define $f(w)=\operatorname{Re}((-i)^j C(v,w))$ on $B_0\cap M$. This function has a single-valued discrete conjugate on $B_1\cap M$, namely $g(w)=\operatorname{Im}((-i)^j C(v,w))$. More precisely, extend $f$ and $g$ by zero to all lattice sites outside their respective domains. Then $(f,g)$ satisfies the finite-dual discrete Cauchy–Riemann equations at every white vertex of $M$ other than $v$. The same function $g$ works on the entire class, including when $P$ has holes.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)
- [Finite-dual discrete Cauchy–Riemann equations](kenyon-finite-dual-cr-equations.md)

## Proof depends on

- [The source in the finite coupling-column equations](kenyon-finite-coupling-cr-source.md)

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, §4.1, Lemma 9, item 3 in both parity cases and its proof, pp. 10–11.
