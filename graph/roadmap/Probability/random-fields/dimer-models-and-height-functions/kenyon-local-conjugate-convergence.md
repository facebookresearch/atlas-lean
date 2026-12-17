# Local convergence of Kenyon’s discrete harmonic conjugate modulo constants

Let $U$ be a bounded smooth Jordan domain whose boundary near a marked point $b$ is straight and horizontal or vertical. Let $P_\varepsilon$ be tileable marked Temperleyan approximations on mesh $\varepsilon$ with the same flat boundary near the removed root, apart from the root square. Write $C_\varepsilon(v,w)$ for the inverse Kasteleyn entry from a white source $v$ to a black target $w$ in the signed lattice gauge. In mesh units the coordinate residues modulo $2$ of $W_0,W_1,B_0,B_1$ are $(0,0),(1,1),(1,0),(0,1)$, respectively.

Fix $j\in\{0,1\}$ and white sources $v_\varepsilon\in W_j$ in the interior dual with $v_\varepsilon\to z\in U$. Let $D$ be an open disk with closure contained in $U\setminus\{z\}$. For $j=0$, put $u_\varepsilon=\varepsilon^{-1}\operatorname{Re}C_\varepsilon(v_\varepsilon,\cdot)$ on $B_0$ and $h_\varepsilon=\varepsilon^{-1}\operatorname{Im}C_\varepsilon(v_\varepsilon,\cdot)$ on $B_1$. For $j=1$, put $u_\varepsilon=\varepsilon^{-1}\operatorname{Im}C_\varepsilon(v_\varepsilon,\cdot)$ on $B_0$ and $h_\varepsilon=-\varepsilon^{-1}\operatorname{Re}C_\varepsilon(v_\varepsilon,\cdot)$ on $B_1$. In both cases restrict target sites to the interior dual in $D$.

Assume that $u_\varepsilon$ converges to a real harmonic function $u$ on $D$, uniformly over its lattice sites in every compact subset of $D$. Fix $a\in D$ and interior dual sites $a_\varepsilon\in B_1\cap D$ with $a_\varepsilon\to a$. Then $h_\varepsilon(w)-h_\varepsilon(a_\varepsilon)$ converges to $h(w)$ uniformly over its lattice sites in every compact subset of $D$, where $h$ is the unique real function on $D$ for which $u+ih$ is holomorphic and $h(a)=0$.

## Depends on

- [Temperleyan polyominos and the marked boundary approximation](kenyon-temperleyan-polyomino-and-approximation.md)
- [The square-lattice Kasteleyn Laplacian on the black parity classes](kenyon-square-grid-kasteleyn-laplacian.md)

## Proof depends on

- [Discrete analyticity and boundary data of Kenyon’s coupling function](kenyon-discrete-coupling-boundary-data.md)

## Sources

- R. Kenyon, "Conformal invariance of domino tiling", Ann. Probab. 28 (2000), 759–795, doi:10.1214/aop/1019160260, arXiv:math-ph/9910002v1, §5.3, proof of Theorem 13, p. 16 (interior derivative convergence and integration of conjugate increments); §3.1, Eqs. (1)–(2), and §3.3, proof of Lemma 6, p. 9 (discrete Cauchy–Riemann increments and path integration).
