# Symmetry of the vector-valued second fundamental form

**Lemma (Robbin and Salamon, §2.4.1, Lemma 2.31 and Definition 2.32, pp. 102–103).** Let $M\subseteq\mathbb R^n$ be a smooth embedded submanifold. For each $q\in M$, let $\Pi(q):\mathbb R^n\to\mathbb R^n$ be orthogonal projection onto $T_qM$. For $p\in M$ and $u,v\in T_pM$, the vector-valued second fundamental form $B_p(u,v)=(d\Pi(p)[u])v$ satisfies

$$
B_p(u,v)=B_p(v,u)\in (T_pM)^\perp.
$$

**Proof.** In local coordinates choose a smooth map $F$ from a neighborhood of $(0,0)$ in $\mathbb R^2$ to $M$ with $F(0,0)=p$, $\partial_sF(0,0)=u$, and $\partial_tF(0,0)=v$. Along $s\mapsto F(s,0)$, the field $s\mapsto\partial_t F(s,0)$ is tangent and has value $v$ at $s=0$. The Gauss–Weingarten formula identifies $B_p(u,v)$ with the orthogonal projection of $\partial_s\partial_t F(0,0)$ onto $(T_pM)^\perp$. Along $t\mapsto F(0,t)$, applying the same formula to $t\mapsto\partial_s F(0,t)$ identifies $B_p(v,u)$ with the normal projection of $\partial_t\partial_s F(0,0)$. The mixed partial derivatives agree because $F$ is smooth, so their normal projections agree.

## Proof depends on

- [The Gauss–Weingarten formula along a curve](gauss-weingarten-along-a-curve.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=110), §2.4.1, Lemma 2.31 and its proof, equations (2.33)–(2.35), and Definition 2.32, equation (2.36), pp. 102–103.
