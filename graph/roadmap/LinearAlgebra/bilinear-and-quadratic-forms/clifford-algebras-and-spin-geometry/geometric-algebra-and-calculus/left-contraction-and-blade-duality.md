# Left contraction algebra and pseudoscalar duality

The left contraction on a Clifford algebra is the metric adjoint of the outer product, satisfies a graded Leibniz rule for vectors, and converts outer products into contractions via multiplication by the inverse pseudoscalar, recovering the Hodge star.

Let $K$ be a field with $\operatorname{char}(K) \ne 2$ and let $(V, Q)$ be an $n$-dimensional quadratic space over $K$ ($n \ge 1$). For homogeneous multivectors $A_r \in C\ell^{(r)}(V, Q)$ and $B_s \in C\ell^{(s)}(V, Q)$, define the **left contraction** $A_r \lrcorner B_s = \langle A_r B_s \rangle_{s - r}$ (understood as $0$ when $r > s$) and the **right contraction** $A_r \llcorner B_s = \langle A_r B_s \rangle_{r - s}$ ($0$ when $r < s$), both extended bilinearly to all of $C\ell(V, Q)$. Define the **scalar product** $A * B = \langle A B \rangle_0$. Then:

1. **Adjointness with the outer product:** For all multivectors $A, B, C \in C\ell(V, Q)$,

$$
(A \wedge B) * C = A * (B \lrcorner C), \qquad (A \wedge B) \lrcorner C = A \lrcorner (B \lrcorner C).
$$

2. **Graded Leibniz rule for vectors:** For every vector $a \in V$ and all multivectors $B, C \in C\ell(V, Q)$,

$$
a \lrcorner (B \wedge C) = (a \lrcorner B) \wedge C + \alpha(B) \wedge (a \lrcorner C),
$$

where $\alpha$ is the grade involution.

3. **Pseudoscalar duality and Hodge star:** Suppose $Q$ is nondegenerate and let $I = e_1 \cdots e_n$ be the volume element for an orthogonal basis $\{e_1, \dots, e_n\}$ of $(V, Q)$ ($I^2 \in K^\times$, hence $I^{-1} = (I^2)^{-1} I$). Define the **geometric dual** $A^* = A I^{-1}$ (which maps grade $k$ to grade $n - k$). Then for all $A, B \in C\ell(V, Q)$,

$$
(A \wedge B) I^{-1} = A \lrcorner (B I^{-1}), \qquad (A \lrcorner B) I^{-1} = A \wedge (B I^{-1}).
$$

Over $\mathbb{R}$ with positive-definite metric and positively oriented orthonormal basis, $A \mapsto \tilde{A} I$ agrees with the classical Euclidean Hodge star operator $\star$ on $\Lambda(V)$.

## Depends on

- [Inner and outer decomposition of the geometric product](geometric-product-inner-and-outer-decomposition.md)
- [Volume element and center of a nondegenerate Clifford algebra](../clifford-structure-and-classification/clifford-volume-element-and-center.md)
- [Hodge Star spec](../../../multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/hodge-star-operator/hodge-star-spec.md)

## Proof depends on

- [Inner and outer decomposition of the geometric product](geometric-product-inner-and-outer-decomposition.md)
- [Volume element and center of a nondegenerate Clifford algebra](../clifford-structure-and-classification/clifford-volume-element-and-center.md)
- [Hodge Star spec](../../../multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/hodge-star-operator/hodge-star-spec.md)

## Sources

- L. Dorst, D. Fontijne, and S. Mann, [*Geometric Algebra for Computer Science*](https://doi.org/10.1016/B978-0-12-369465-2.X5000-2), Morgan Kaufmann, 2007, Ch. 3 and Appendix B (pp. 589–596).
- P. Lounesto, [*Clifford Algebras and Spinors*](https://doi.org/10.1017/CBO9780511526022), 2nd ed., Cambridge University Press, 2001, Ch. 3 (pp. 33–49).
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 4, §4.1 (p. 85).
