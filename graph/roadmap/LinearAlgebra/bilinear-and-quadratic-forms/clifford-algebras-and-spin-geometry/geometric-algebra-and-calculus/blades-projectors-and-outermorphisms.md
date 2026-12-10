# Invertible blades, orthogonal projection, and outermorphisms

An invertible $k$-blade represents a nondegenerate $k$-dimensional subspace together with closed-form projection and rejection formulas, and every linear map extends uniquely to a grade-preserving outermorphism encoding its determinant and metric adjoint.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, and let $(V, Q)$ be an $n$-dimensional quadratic space over $K$ ($n = \dim_K V \ge 1$). A **$k$-blade** ($0 \le k \le n$) is an outer product $B = v_1 \wedge \cdots \wedge v_k$ of $k$ vectors in $V$ (with $0$-blades being scalars).

1. **Subspace representation and projection:** If $B = v_1 \wedge \cdots \wedge v_k$ is a nonzero $k$-blade, its **outer-product null space** $W = \{x \in V : x \wedge B = 0\} = \operatorname{span}_K\{v_1, \dots, v_k\}$ has dimension $k$. The subspace $W$ is $Q$-nondegenerate if and only if $B^2 \in K^\times$ (equivalently $B$ is invertible in $C\ell(V, Q)$ with $B^{-1} = \tilde{B}/(B \tilde{B})$), in which case every $x \in V$ splits orthogonally as $x = P_W(x) + P_{W^\perp}(x)$ with

$$
P_W(x) = (x \lrcorner B) B^{-1}, \qquad P_{W^\perp}(x) = (x \wedge B) B^{-1}.
$$

2. **Outermorphism extension:** Every $K$-linear map $f : V \to V'$ between finite-dimensional quadratic spaces extends uniquely to a grade-preserving linear map $\underline{f} : C\ell(V, Q) \to C\ell(V', Q')$ satisfying $\underline{f}(1) = 1$, $\underline{f}(v) = f(v)$ for $v \in V$, and $\underline{f}(A \wedge B) = \underline{f}(A) \wedge \underline{f}(B)$ for all $A, B \in C\ell(V, Q)$.
3. **Determinant and adjoint-contraction laws:** When $(V, Q)$ is nondegenerate with volume element $I$ and $f : V \to V$ is an endomorphism with $Q$-adjoint $\bar{f}$ ($B_Q(f(u), v) = B_Q(u, \bar{f}(v))$), $\underline{f}(I) = \det(f)\, I$ and for all $A, B \in C\ell(V, Q)$ (with left contraction extended bilinearly),

$$
\underline{\bar{f}}\bigl(\underline{f}(A) \lrcorner B\bigr) = A \lrcorner \underline{\bar{f}}(B), \qquad \underline{f}\bigl(\underline{\bar{f}}(A) \lrcorner B\bigr) = A \lrcorner \underline{f}(B).
$$

4. **Isometries as Clifford automorphisms:** A linear endomorphism $f : V \to V$ is an orthogonal isometry ($f \in \mathrm{O}(V, Q)$) if and only if its outermorphism $\underline{f}$ is an algebra automorphism of $C\ell(V, Q)$.

## Depends on

- [Inner and outer decomposition of the geometric product](geometric-product-inner-and-outer-decomposition.md)
- [Left contraction algebra and pseudoscalar duality](left-contraction-and-blade-duality.md)

## Proof depends on

- [Inner and outer decomposition of the geometric product](geometric-product-inner-and-outer-decomposition.md)
- [Left contraction algebra and pseudoscalar duality](left-contraction-and-blade-duality.md)

## Sources

- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 3.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 4, §4.4 (p. 103).
- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 4.
