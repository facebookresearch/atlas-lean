# Contraction along a null pair

Let $k$ be a nonzero null vector in a Lorentzian tangent space of dimension $n\ge3$ and signature $(-,+,\ldots,+)$. There is a basis $(k,\ell,e_1,\ldots,e_{n-2})$ in which the metric matrix and its inverse are both

$$
\begin{pmatrix}0&-1\\-1&0\end{pmatrix}\oplus I_{n-2}.
$$

Let $T$ be a real bilinear form such that for every $v$,

$$
T(k,v)=a\,g(k,v),\qquad T(v,k)=b\,g(v,k)
$$

for fixed real $a,b$. Its restriction to $k^\perp$ induces a form $t$ on $k^\perp/\mathbb R k$. In any such basis the classes $[e_i]$ are orthonormal for the induced metric and the contraction with both indices raised on the second copy satisfies

$$
\sum_{p,q,r,s}g^{pr}g^{qs}T_{pq}T_{rs}
=2ab+\sum_{i,j=1}^{n-2}t([e_i],[e_j])^2.
$$

No symmetry of $T$ is assumed.

## Depends on

- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Null tangent vectors](../lorentzian-geometry-and-causal-structure/is-null.md)
- [Screen metric, optical endomorphism and expansion](null-screen-expansion.md)

## Proof depends on

- [Existence of an orthonormal basis](../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Descent of a bilinear pairing to quotients](../../../LinearAlgebra/bilinear-and-quadratic-forms/descending-a-pairing-to-two-quotient-modules/pairings-that-vanish-on-discarded-directions.md)

## Expansion

Choose a timelike vector paired to $-1$ with $k$ and add a multiple of $k$ to make it null. Pair the entries with an $\ell$ index with those having a $k$ index in the same slot.

## Sources

Derived here. The [screen expansion](null-screen-expansion.md) fixes the screen and trace conventions.
