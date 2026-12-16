# Davenport's q method and uniqueness in Wahba's problem

Davenport’s method turns attitude estimation from vector measurements into a symmetric eigenvalue problem. The best-fitting rotation is unique exactly when the largest eigenvalue is simple.

**Theorem.** Let $b_1, \dots, b_n$ and $r_1, \dots, r_n$ be unit vectors in $\mathbb{R}^3$, $a_1, \dots, a_n \ge 0$ weights, $L$ [Wahba's loss function](wahba-s-loss-function.md) of these data, $B = \sum_i a_i b_i r_i^{\mathsf T}$ and $\lambda_0 = \sum_i a_i$. Put $\sigma = \operatorname{tr} B$, $S = B + B^{\mathsf T}$ and $z = (B_{23} - B_{32},\ B_{31} - B_{13},\ B_{12} - B_{21})^{\mathsf T}$, so that $z = \sum_i a_i\, b_i \times r_i$, and let $K$ be the symmetric $4 \times 4$ matrix

$$
K = \begin{pmatrix} S - \sigma I & z \\ z^{\mathsf T} & \sigma \end{pmatrix}.
$$

For a unit vector $q = (q_1, q_2, q_3, q_4) \in \mathbb{R}^4$ with vector part $v = (q_1, q_2, q_3)$ and scalar part $q_4$, let

$$
A(q) = (q_4^2 - \lVert v \rVert^2)\, I + 2\, v v^{\mathsf T} - 2\, q_4 [v]_\times ,
$$

where $[v]_\times u = v \times u$. Then:

1. $A(q) \in SO(3)$ for every unit $q$; every matrix of $SO(3)$ is $A(q)$ for some unit $q$; and for unit $p, q$, $A(p) = A(q)$ if and only if $p = \pm q$.
2. $\operatorname{tr}\big(A(q) B^{\mathsf T}\big) = q^{\mathsf T} K q$ for every unit $q$.
3. Let $\lambda_{\max}$ be the largest eigenvalue of $K$. The minimum of $L$ over $SO(3)$ is $\lambda_0 - \lambda_{\max}$, and $A(q)$ attains it exactly when $q$ is a unit eigenvector of $K$ for $\lambda_{\max}$.
4. The minimizer of $L$ over $SO(3)$ is unique if and only if $\lambda_{\max}$ is a simple eigenvalue of $K$.

**Proof.** Identify $q$ with the quaternion $u = q_4 + q_1 i + q_2 j + q_3 k$, and let $R(w)$ be the matrix of $x \mapsto w x \bar w$ on the pure imaginary quaternions in the basis $i, j, k$. Expanding $\bar u x u$ gives $A(q) = R(\bar u)$. For a unit quaternion $w$, $R(w) \in SO(3)$, $R(-w) = R(w)$, $R$ is multiplicative, and $R(w) = I$ only for $w = \pm 1$. So $A(q) \in SO(3)$; if $A(p) = A(q)$ with $p \leftrightarrow u'$, then $R(\bar u' u) = R(\bar u') R(u) = R(\bar u) R(u) = R(\bar u u) = I$, so $\bar u' u = \pm 1$ and $u = \pm u'$. Every $W \in SO(3)$ fixes a unit vector $e$ and acts on the plane orthogonal to $e$ as a planar rotation through an angle $\theta$, so $W$ is the Rodrigues matrix of $(e, \theta)$, which is $R(w)$ for $w = \cos(\theta/2) + \sin(\theta/2)(e_1 i + e_2 j + e_3 k)$, hence $W = A(q)$ for the $q$ with $\bar u = w$. This proves part 1.

For part 2, with $[v]_\times$ as above, $\operatorname{tr}([v]_\times B^{\mathsf T}) = -v^{\mathsf T} z$ and $2\, v^{\mathsf T} B v = v^{\mathsf T} S v$, so

$$
\operatorname{tr}\big(A(q) B^{\mathsf T}\big) = (q_4^2 - \lVert v \rVert^2)\,\sigma + v^{\mathsf T} S v + 2 q_4\, z^{\mathsf T} v = v^{\mathsf T}(S - \sigma I)\, v + 2 q_4\, z^{\mathsf T} v + \sigma q_4^2 = q^{\mathsf T} K q .
$$

For part 3, by part 1 and the identity $L(A) = \lambda_0 - \operatorname{tr}(A B^{\mathsf T})$ on orthogonal matrices from [the SVD solution](svd-solution-of-wahba-s-problem.md), minimizing $L$ over $SO(3)$ is maximizing $q^{\mathsf T} K q$ over unit $q$. Write $q = \sum_j c_j w_j$ in an orthonormal eigenbasis $w_1, \dots, w_4$ of $K$ with eigenvalues $\lambda_j$; then $q^{\mathsf T} K q = \sum_j \lambda_j c_j^2 \le \lambda_{\max}$ with $\sum_j c_j^2 = 1$, and equality holds exactly when $c_j = 0$ for every $\lambda_j < \lambda_{\max}$, that is, when $q$ is an eigenvector for $\lambda_{\max}$.

For part 4, if $\lambda_{\max}$ is simple, its unit eigenvectors are $\pm q$, which give the same matrix by part 1. If its eigenspace has dimension at least $2$, it contains two orthogonal unit vectors $p, q$; since $p \ne \pm q$, part 1 gives $A(p) \ne A(q)$, two distinct minimizers.

## Depends on

- [Wahba's loss function](wahba-s-loss-function.md)
- [The rotation matrix of a unit quaternion is in SO(3)](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-mem-special-orthogonal-group.md): the matrices $A(q)$ are rotations
- [Oriented cross product in Euclidean three-space](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [The SVD solution of Wahba's problem](svd-solution-of-wahba-s-problem.md): the identity $L(A) = \lambda_0 - \operatorname{tr}(A B^{\mathsf T})$
- [The quaternion rotation matrix is multiplicative](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-mul.md)
- [Rot Matrix neg](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-neg.md): $q$ and $-q$ give the same rotation
- [Unit quaternions with identity rotation matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation/rot-matrix-eq-one-iff.md)
- [Rotations in odd dimension fix a unit vector](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/fixed-vectors-of-orthogonal-transformations/exists-dot-product-self-eq-one-and-mul-v.md)
- [Real planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/real-planar-rotation-matrices.md)
- [Rodrigues matrix of an axis-angle rotation](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/unit-quaternions-and-rotations-of-space/quaternion-rotation-axis-angle/rot-matrix-axis-angle.md): every rotation is a quaternion rotation
- [Ky Fan maximum principle (upper bound)](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/trace-le-sum-eigenvalues.md): the bound $q^{\mathsf T} K q \le \lambda_{\max}$ for unit $q$, the case of one column
- [Oriented cross product in Euclidean three-space](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Sources

- F. L. Markley, *Statistical Attitude Determination*, NASA Goddard Space Flight Center, review article, NASA Technical Reports Server document 20180000027, [NASA review](https://ntrs.nasa.gov/citations/20180000027), section "Single Frame Methods", subsection "Davenport's q Method", Eqs. (8)–(13) and the paragraph after Eq. (13): the quaternion form of $\operatorname{tr}(A B^{\mathsf T})$ with the symmetric traceless matrix $K$ built from $S = B + B^{\mathsf T}$, $\operatorname{tr} B$ and $z = \sum_i a_i b_i \times r_i$; the optimal unit quaternion as the normalized eigenvector of $K$ with the largest eigenvalue; and "There is no unique solution if the two largest eigenvalues of K are equal", which means the data do not determine the attitude uniquely. Subsection "Quaternion Estimator (QUEST)", Eq. (21), gives the optimized loss $\lambda_0 - \lambda_{\max}$.
- F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard Space Flight Center, 1998, NASA Technical Reports Server document 19990052720, [NASA tutorial](https://ntrs.nasa.gov/citations/19990052720), Introduction (Euler's theorem: every attitude matrix is a rotation about an axis) and section "Direct Quaternion Method", Eq. (42), for the attitude matrix of a unit quaternion in this sign convention.
