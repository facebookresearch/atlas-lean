# Sobolev localization by a smooth cutoff

Let $n\ge 1$ be an integer, let $\Omega\subseteq\mathbb R^n$ be open, and let $V$ be open with compact closure contained in $\Omega$. Fix $1\le p\le\infty$. Suppose $u\in W^{1,p}_{\mathrm{loc}}(\Omega)$, meaning that $u$ belongs to $W^{1,p}(U)$ on every open $U$ with compact closure contained in $\Omega$.

There is a smooth real-valued function $\eta$ on $\Omega$ that equals $1$ on $V$ and whose support, the closure in $\mathbb R^n$ of its nonzero set, is compact and contained in $\Omega$. For any such $\eta$, let $w$ equal $\eta u$ on $\Omega$ and zero elsewhere. Then $w$ has compact support and belongs to $W^{1,p}(\mathbb R^n)\cap W^{1,1}(\mathbb R^n)$. For each $i=1,\ldots,n$, its weak derivative $D_iw$ is the zero extension of $\eta D_i u+u\,\partial_i\eta$, where $\partial_i\eta$ is the ordinary partial derivative. In particular, $w=u$ and $D_iw=D_i u$ Lebesgue-almost everywhere on $V$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev class `W^{k,p}(U)`](../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak partial derivative on an open set](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, "Sobolev Spaces", Aalto University lecture notes, 2026 edition, §2.6, opening of the proof of Theorem 2.36, p. 56; §1.3, Lemma 1.14(5) and its first-order proof, pp. 9–10. https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf
