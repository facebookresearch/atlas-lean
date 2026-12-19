# The Gauss–Weingarten formula along a curve

**Lemma (Robbin and Salamon, §2.4.1, equation (2.37), p. 104).** Let $M\subseteq\mathbb R^n$ be a smooth embedded submanifold, and let $\Pi(p)$ be the orthogonal projection onto $T_pM$ for $p\in M$. Let $\gamma:I\to M$ be a smooth curve on an open interval $I\subseteq\mathbb R$, and let $V:I\to\mathbb R^n$ be smooth with $V(t)\in T_{\gamma(t)}M$ for all $t\in I$. At each $t\in I$, writing $p=\gamma(t)$, the ambient derivative splits as

$$
V'(t)=\Pi(p)V'(t)+(d\Pi(p)[\gamma'(t)])V(t).
$$

The first summand is tangent to $M$ at $p$, and the second lies in the normal space $(T_pM)^\perp$. Here $d\Pi(p)[\gamma'(t)]$ is the derivative of the smooth projection map in the direction $\gamma'(t)$, viewed as a linear map on $\mathbb R^n$.

**Proof.** Since $V$ is tangent along $\gamma$, it satisfies $V(t)=\Pi(\gamma(t))V(t)$. Differentiating by the product and chain rules gives the displayed equality. The first term is the orthogonal projection of $V'(t)$ onto $T_pM$, so the second term, $V'(t)-\Pi(p)V'(t)$, is the normal projection.

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=110), §2.4.1, equations (2.33)–(2.35) and Lemma 2.31, pp. 102–103; equation (2.37), p. 104.
