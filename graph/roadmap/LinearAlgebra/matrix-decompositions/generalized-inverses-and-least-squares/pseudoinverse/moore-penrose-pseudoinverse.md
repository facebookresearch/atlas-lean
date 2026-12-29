# Pseudoinverse of a linear map

Let $T:V\to W$ be a linear map of real or complex inner product spaces, with $V$ finite-dimensional. For $w\in W$, let $p$ be the orthogonal projection of $w$ onto the range $T(V)$; that is, $p\in T(V)$ and $w-p$ is perpendicular to $T(V)$. The **pseudoinverse** $T^\dagger:W\to V$ sends $w$ to the unique vector in $(\ker T)^\perp$ that $T$ sends to $p$. Equivalently, writing $S:(\ker T)^\perp\to T(V)$ for the restriction of $T$,

$$T^\dagger w=S^{-1}p.$$

This definition allows either space to be zero and does not require $W$ to be finite-dimensional.

## Sources

- S. Axler, [*Linear Algebra Done Right*, 4th ed.](https://linear.axler.net/LADR4e.pdf), Springer, 2024, §6C, 6.67 (restriction to the orthogonal complement of the kernel), p. 220, and 6.68 (definition of the pseudoinverse), p. 221.
