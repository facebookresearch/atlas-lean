# Burkholder's sharp martingale transform inequality

Transforming a martingale by a predictable sequence bounded by one increases its $L^p$ norm, for $1<p<\infty$, by at most the factor $p^*-1$, and this constant is sharp.

**Theorem (Burkholder).** Let $1<p<\infty$ and $p^*=\max(p,p/(p-1))$. Let $f=(f_n)_{n\ge0}$ be a real-valued martingale with respect to a filtration $(\mathcal F_n)$, with differences $d_0=f_0$ and $d_k=f_k-f_{k-1}$ for $k\ge1$, and let $(v_k)_{k\ge0}$ be a predictable sequence ($v_k$ is $\mathcal F_{k-1}$-measurable, $v_0$ constant) with $|v_k|\le1$. Let $g_n=\sum_{k=0}^nv_kd_k$. Then

$$\sup_n\|g_n\|_{L^p}\le(p^*-1)\,\sup_n\|f_n\|_{L^p},$$

and the constant $p^*-1$ cannot be replaced by any smaller number.

## Expansion

Assume that sup_n ||f_n||_p is finite, since otherwise there is nothing to prove; then U(f_n, g_n) below is integrable. Construct Burkholder's special function, a biconcave-type majorant U(x, y) of |y|^p - (p*-1)^p |x|^p that is concave along lines in the directions allowed by the transform. Show that U(f_n, g_n) is a supermartingale, so its expectation is at most E U(f_0, g_0), which is nonpositive. Prove sharpness by constructing explicit martingales, for example from stopped Brownian motion via an embedding, for which the ratio approaches p* - 1.

## Depends on

- [Doob's $L^p$ maximal inequality](../../doob-s-lp-maximal-inequality/doob-lp-maximal-inequality.md)

## Proof depends on

- [Doob's $L^p$ maximal inequality](../../doob-s-lp-maximal-inequality/doob-lp-maximal-inequality.md)
- [Orthogonality of martingale increments](../../square-integrable-martingales/integral-sub-mul-eq-zero.md)

## Sources

- D. L. Burkholder, Boundary value problems and sharp inequalities for martingale transforms, Annals of Probability 12 (1984), 647-702, <https://doi.org/10.1214/aop/1176993220>.
