# TRIAD attitude from two vector observations

**Theorem.** Let $r_1, r_2$ be unit vectors of a reference frame and $b_1, b_2$ unit vectors of a body frame in $\mathbb{R}^3$, with $r_1 \times r_2 \ne 0$ and $b_1 \times b_2 \ne 0$. Put

$$
r_3 = \frac{r_1 \times r_2}{\lVert r_1 \times r_2 \rVert}, \qquad b_3 = \frac{b_1 \times b_2}{\lVert b_1 \times b_2 \rVert},
$$

and define the TRIAD matrix

$$
A_T = b_1 r_1^{\mathsf T} + b_3 r_3^{\mathsf T} + (b_1 \times b_3)(r_1 \times r_3)^{\mathsf T}.
$$

1. $A_T \in SO(3)$, $A_T r_1 = b_1$ and $A_T r_3 = b_3$.
2. $A_T r_2 = b_2$ if and only if $b_1 \cdot b_2 = r_1 \cdot r_2$.
3. If $b_1 \cdot b_2 = r_1 \cdot r_2$, then $A_T$ is the only matrix $A \in SO(3)$ with $A r_1 = b_1$ and $A r_2 = b_2$.

**Proof.** The vectors $r_1$, $r_3$, $r_1 \times r_3$ form a right-handed orthonormal basis, since $r_3$ is a unit vector orthogonal to $r_1$; so do $b_1$, $b_3$, $b_1 \times b_3$. Hence $A_T = P Q^{\mathsf T}$, where $Q$ has columns $r_1, r_3, r_1 \times r_3$ and $P$ has columns $b_1, b_3, b_1 \times b_3$. Both lie in $SO(3)$, so $A_T$ does, and $A_T$ maps each column of $Q$ to the matching column of $P$. This is part 1.

Since $(r_1 \times r_2) \times r_1 = r_2 - (r_1 \cdot r_2)\, r_1$,

$$
r_2 = (r_1 \cdot r_2)\, r_1 + \lVert r_1 \times r_2 \rVert\, (r_3 \times r_1),
$$

and likewise

$$
b_2 = (b_1 \cdot b_2)\, b_1 + \lVert b_1 \times b_2 \rVert\, (b_3 \times b_1).
$$

As $r_3 \times r_1 = -(r_1 \times r_3)$, part 1 gives $A_T (r_3 \times r_1) = b_3 \times b_1$, so

$$
A_T r_2 = (r_1 \cdot r_2)\, b_1 + \lVert r_1 \times r_2 \rVert\, (b_3 \times b_1).
$$

If $r_1 \cdot r_2 = b_1 \cdot b_2$, then $\lVert r_1 \times r_2 \rVert = \lVert b_1 \times b_2 \rVert$, as each squared length is one minus the squared dot product, and the right side is $b_2$. Conversely, if $A_T r_2 = b_2$, then $b_1 \cdot b_2 = A_T r_1 \cdot A_T r_2 = r_1 \cdot r_2$, because $A_T$ is orthogonal. This is part 2.

For part 3, a rotation $A$ preserves cross products, so $A r_1 = b_1$ and $A r_2 = b_2$ give $A (r_1 \times r_2) = b_1 \times b_2$. The vectors $r_1$, $r_2$, $r_1 \times r_2$ form a basis of $\mathbb{R}^3$, and $A$ and $A_T$ agree on it, so $A = A_T$.

## Expansion

Statement prerequisites:

- [Oriented cross product in Euclidean three-space](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/cross.md)

Proof prerequisites:

- [Oriented cross product in Euclidean three-space](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/cross.md)
- [An orthogonal map transforms cross products with its determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md)
- [Orthogonality of the cross product](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/inner-self-cross.md)
- [The vector triple-product identity](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/cross-cross-eq-smul-sub-smul.md)
- [The scalar triple product equals a determinant](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/inner-cross-eq-det.md): each orthonormal frame completed by its oriented cross product has determinant one.
- [Lagrange’s identity for two cross products](../../../../LinearAlgebra/multilinear-algebra/multilinear-and-alternating-maps/cross-products-and-scalar-triple-products/inner-cross-cross.md)

## Sources

- F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard Space Flight Center, 1998, NASA Technical Reports Server document 19990052720, [NASA tutorial](https://ntrs.nasa.gov/citations/19990052720), section "TRIAD", Eqs. (3)–(9) and the paragraph after Eq. (14): the TRIAD algorithm of H. D. Black (1964), the cross products $r_3$ and $b_3$ (undefined when a pair is parallel or antiparallel), the estimate $A_{T1}$, which is $A_T$ above, the identities $A_{T1} r_1 = b_1$ and $A_{T1} r_3 = b_3$, the fact that $A_{T1}$ satisfies both observation equations when $b_1 \cdot b_2 = r_1 \cdot r_2$, and the fact that the TRIAD estimates then agree because they map the same basis of the reference frame to the same basis of the body frame.
