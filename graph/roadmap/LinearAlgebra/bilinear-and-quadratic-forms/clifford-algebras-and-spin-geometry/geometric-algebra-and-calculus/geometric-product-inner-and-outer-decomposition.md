# Inner and outer decomposition of the geometric product

In a Clifford algebra over a field of characteristic not two, the geometric product of two vectors decomposes into the sum of their symmetric inner product and antisymmetric outer product, extending to any vector multiplying a homogeneous $r$-vector and to the general multivector outer product.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$, let $(V, Q)$ be a finite-dimensional quadratic space over $K$ with polar symmetric bilinear form $B_Q(a, b) = \frac{1}{2}(Q(a + b) - Q(a) - Q(b))$, and let $\langle \cdot \rangle_k : C\ell(V, Q) \to C\ell^{(k)}(V, Q)$ be the multivector grade projection. For homogeneous multivectors $A_r \in C\ell^{(r)}(V, Q)$ and $B_s \in C\ell^{(s)}(V, Q)$, define the **outer (wedge) product** $A_r \wedge B_s = \langle A_r B_s \rangle_{r + s}$ (extended bilinearly to all of $C\ell(V, Q)$, matching the exterior product transported through $\Phi_Q : C\ell(V, Q) \xrightarrow{\sim} \Lambda(V)$).

1. **Vector–vector decomposition:** For all vectors $a, b \in V \subset C\ell(V, Q)$, writing $a \cdot b = \langle a b \rangle_0 = \frac{1}{2}(a b + b a) = B_Q(a, b)$ and $a \wedge b = \langle a b \rangle_2 = \frac{1}{2}(a b - b a)$,

$$
a b = a \cdot b + a \wedge b.
$$

In particular, $a$ and $b$ commute ($a b = b a$) if and only if they are linearly dependent ($a \wedge b = 0$), and they anticommute ($a b = -b a$) if and only if they are $Q$-orthogonal ($a \cdot b = 0$).

2. **Vector–$r$-vector decomposition:** For any vector $a \in V$ and any homogeneous $r$-vector $A_r \in C\ell^{(r)}(V, Q)$ ($r \ge 0$), the geometric product $a A_r$ contains only grades $r - 1$ and $r + 1$:

$$
a A_r = a \lrcorner A_r + a \wedge A_r,
$$

where the **left contraction** $a \lrcorner A_r = \langle a A_r \rangle_{r - 1} = \frac{1}{2}\bigl(a A_r - (-1)^r A_r a\bigr)$ (zero for $r = 0$) and the **outer product** $a \wedge A_r = \langle a A_r \rangle_{r + 1} = \frac{1}{2}\bigl(a A_r + (-1)^r A_r a\bigr)$ match the interior product and exterior product transported through $\Phi_Q$.

## Depends on

- [Multivector grade projection in a Clifford algebra](../clifford-structure-and-classification/multivector-grade-projection.md)

## Proof depends on

- [Multivector grade projection in a Clifford algebra](../clifford-structure-and-classification/multivector-grade-projection.md)

## Sources

- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 1.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 4, §4.1 (p. 85).
- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 6.
