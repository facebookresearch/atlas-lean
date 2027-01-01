# The two-site coupling source on the augmented black graph

Let $P$ be a finite Temperleyan polyomino of mesh $\varepsilon>0$ admitting a domino tiling, with interior dual $M$. Let $K$ be the symmetric signed Kasteleyn matrix with weights $1,i,-1,-i$ from a white vertex to its east, north, west and south neighbors, respectively, and zero entries for nonedges, with coupling entries $C(v,w)=(K^{-1})_{w,v}$. Let $Y$ be the $B_0$ sites outside $M$ at distance $\varepsilon$ from a white vertex of $M$, and let $V$ be the exposed $B_0$ sites added at the inner boundaries of $P$. On $(B_0\cap M)\cup Y$, connect sites at axial distance $2\varepsilon$ exactly when their midpoint is a white vertex of $M$. Use the positive graph Laplacian $\Delta f(x)=\sum_{y\sim x}(f(x)-f(y))$. Fix $j\in\{0,1\}$ and $v\in W_j\cap M$. Set $a_0=\varepsilon$, $a_1=i\varepsilon$, and assume both $v+a_j$ and $v-a_j$ lie in $(B_0\cap M)\setminus V$. Define $f(w)=\operatorname{Re}((-i)^j C(v,w))$ on $B_0\cap M$ and $f=0$ on $Y$. Then on $(B_0\cap M)\setminus V$,

$$
\Delta f=(-1)^j\bigl(\delta_{v+a_j}-\delta_{v-a_j}\bigr),
$$

where $\delta_z$ is one at $z$ and zero at every other vertex. The equation imposes no value of $\Delta f$ at the exposed sites.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)

## Proof depends on

- [The source in the finite coupling-column equations](kenyon-finite-coupling-cr-source.md)

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, §4.1, Lemma 9, items 1–2 in both parity cases, and Fig. 5, pp. 10–11; §5.3, p. 14 for mesh scaling.
