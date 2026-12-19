# Two-vector identifiability in Wahba's problem

**Theorem.** Let $b_1, b_2$ and $r_1, r_2$ be unit vectors in $\mathbb{R}^3$, let $a_1, a_2 > 0$, let $L$ be [Wahba's loss function](wahba-s-loss-function.md) of these two observations, and let $B = a_1 b_1 r_1^{\mathsf T} + a_2 b_2 r_2^{\mathsf T}$ have singular values $s_1 \ge s_2 \ge s_3 \ge 0$. Then

$$
s_3 = 0, \qquad s_1 s_2 = a_1 a_2\, \lVert b_1 \times b_2 \rVert\, \lVert r_1 \times r_2 \rVert ,
$$

and $L$ has a unique minimizer over $SO(3)$ if and only if $b_1 \times b_2 \ne 0$ and $r_1 \times r_2 \ne 0$, that is, if and only if neither pair is parallel or antiparallel. In particular, if $b_i = A_0 r_i$ for $i = 1, 2$ and some $A_0 \in SO(3)$, and $r_1 \times r_2 \ne 0$, then $A_0$ is the unique minimizer of $L$ over $SO(3)$.

**Proof.** $B$ has rank at most $2$, so $s_3 = 0$. The adjugate of a matrix $x_1 y_1^{\mathsf T} + x_2 y_2^{\mathsf T}$ of $3 \times 3$ size is $(y_1 \times y_2)(x_1 \times x_2)^{\mathsf T}$, as its cofactors are the $2 \times 2$ minors, so

$$
\operatorname{adj} B^{\mathsf T} = a_1 a_2\, (b_1 \times b_2)(r_1 \times r_2)^{\mathsf T}.
$$

If $B = U S V^{\mathsf T}$ is a singular value decomposition, then

$$
\operatorname{adj} B^{\mathsf T} = \operatorname{adj}(U)^{\mathsf T}\operatorname{adj}(S)\operatorname{adj}(V), \qquad \operatorname{adj} S = \operatorname{diag}(s_2 s_3,\ s_1 s_3,\ s_1 s_2) = \operatorname{diag}(0, 0, s_1 s_2),
$$

where $\operatorname{adj} Q = (\det Q)\, Q^{\mathsf T}$ for orthogonal $Q$. Orthogonal factors preserve the Frobenius norm, so taking Frobenius norms gives the stated value of $s_1 s_2$.

As in the proof of [the SVD solution](svd-solution-of-wahba-s-problem.md), with $d = \det U \det V$, $D = \operatorname{diag}(1, 1, d)$ and a rotation $W = D U^{\mathsf T} A V$ of axis $e$ and angle $\theta$, and since $s_3 = 0$,

$$
\operatorname{tr}(A B^{\mathsf T}) = s_1 + s_2 - (1 - \cos\theta)\big[e_1^2 s_2 + e_2^2 s_1 + e_3^2 (s_1 + s_2)\big],
$$

and $A$ minimizes $L$ over $SO(3)$ exactly when the bracketed term times $1 - \cos\theta$ vanishes. If $s_2 > 0$, all three coefficients are positive and the bracket is positive for every unit $e$, so the only minimizer is the one with $\cos\theta = 1$, that is, $W = I$ and $A = U D V^{\mathsf T}$. If $s_2 = 0$, every rotation $W$ about $e = (1, 0, 0)$ gives the maximal value, and these give infinitely many minimizers $A = U D W V^{\mathsf T}$. Since $s_1 \ge s_2$, $s_2 > 0$ is equivalent to $s_1 s_2 > 0$, which by the formula above is equivalent to both cross products being nonzero.

For the last statement, $L(A_0) = 0 \le L(A)$ for all $A$, so $A_0$ is a minimizer; and $b_1 \times b_2 = A_0 r_1 \times A_0 r_2 = A_0 (r_1 \times r_2) \ne 0$, because a rotation preserves cross products, so the minimizer is unique.

## Depends on

- [Wahba's loss function](wahba-s-loss-function.md)
- [Real singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md): the singular values $s_1, s_2, s_3$
- [Oriented cross product in Euclidean three-space](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [The SVD solution of Wahba's problem](svd-solution-of-wahba-s-problem.md): the trace identity and the axis-angle form of $\operatorname{tr}(A B^{\mathsf T})$
- [Rotations in odd dimension fix a unit vector](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/fixed-vectors-of-orthogonal-transformations/exists-dot-product-self-eq-one-and-mul-v.md)
- [Rodrigues matrix of an axis-angle rotation](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/quaternion-rotation-axis-angle/rot-matrix-axis-angle.md)
- [Oriented cross product in Euclidean three-space](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)
- [An orthogonal map transforms cross products with its determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/cross-products-under-a-real-3-3-matrix/mul-vec-cross-mul-vec-of-mem-orthogonal.md)

## Sources

- F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard Space Flight Center, 1998, NASA Technical Reports Server document 19990052720, [NASA tutorial](https://ntrs.nasa.gov/citations/19990052720). Introduction: one vector measurement cannot determine the attitude, and the attitude is not uniquely determined if either the pair $b_1, b_2$ or the pair $r_1, r_2$ is parallel or antiparallel. Section "The Optimal Solution": Eqs. (18)–(22) ($s_3 = 0$ in the two-observation case), Eq. (25) and the sentence after Eq. (26) (the optimum is unique unless $s_2 = 0$, and $s_2 = 0$ signals that the observations do not determine the attitude), and Eqs. (27), (31) and (32) (the adjugate of $B^{\mathsf T}$ as a product of the two cross products, and $s_1 s_2$ as the weighted product of their lengths). The paper describes itself as primarily a review and tutorial.
- F. L. Markley, *Statistical Attitude Determination*, NASA Goddard Space Flight Center, review article, NASA Technical Reports Server document 20180000027, [NASA review](https://ntrs.nasa.gov/citations/20180000027), section "Single Frame Methods", Eq. (2) and the sentence before it: $b_i = A r_i$ in the absence of measurement errors.
