# Invariant bilinear forms on the homogeneous polynomial module

Let $n \ge 0$ and let $V_n$ be the [homogeneous polynomial module](../finite-dimensional-modules/homogeneous-polynomial-module.md) of degree $n$, with basis $u_i = x^{n-i}y^i$
($0 \le i \le n$). A bilinear form $B$ on $V_n$ is [*invariant*](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/bilinear-forms-invariant-under-a-lie-ring-action/statement.md) if
$B(Xv, w) + B(v, Xw) = 0$ for all $v, w \in V_n$ and all $X \in \mathfrak{sl}_2$, equivalently for $X = E, F, H$.

**Theorem.** The invariant bilinear forms on $V_n$ form a one-dimensional space, spanned by the form $B_n$ with

$$B_n(u_i, u_j) = \begin{cases} (-1)^i \binom{n}{i}^{-1} & \text{if } i + j = n, \\ 0 & \text{otherwise.} \end{cases}$$

The form $B_n$ is nondegenerate and satisfies $B_n(w, v) = (-1)^n B_n(v, w)$: it is symmetric when $n$ is even and alternating when $n$ is odd. So every nonzero
invariant bilinear form on $V_n$ is nondegenerate, symmetric for even $n$ and alternating for odd $n$.

## Expansion

A good expansion states:

- the actions $Hu_i=(n-2i)u_i$, $Eu_i=iu_{i-1}$ and $Fu_i=(n-i)u_{i+1}$ on the basis;
- an invariant form pairs $u_i$ with $u_j$ to zero unless $i+j=n$, and the numbers $B(u_i,u_{n-i})$ satisfy a recursion that leaves one free constant;
- $B_n$ solves this recursion, is nondegenerate and has the stated symmetry.

## Depends on

- [The homogeneous polynomial module $V_n$](../finite-dimensional-modules/homogeneous-polynomial-module.md)
- [Bilinear forms invariant under a Lie ring action](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/semisimple-lie-algebras/bilinear-forms-invariant-under-a-lie-ring-action/statement.md)

## Proof depends on

None.

## Sources

The linked pages give the module $V_n$ and the definition of an invariant form. The result is derived here.
