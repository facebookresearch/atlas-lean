# The SVD solution of Wahba's problem

**Theorem.** Let $b_1, \dots, b_n$ and $r_1, \dots, r_n$ be unit vectors in $\mathbb{R}^3$ and $a_1, \dots, a_n \ge 0$ weights, let $L$ be [Wahba's loss function](wahba-s-loss-function.md) of these data, and put

$$
B = \sum_{i=1}^{n} a_i\, b_i r_i^{\mathsf T}, \qquad \lambda_0 = \sum_{i=1}^{n} a_i .
$$

1. For every orthogonal $3 \times 3$ matrix $A$, $L(A) = \lambda_0 - \operatorname{tr}(A B^{\mathsf T})$. So $A \in SO(3)$ minimizes $L$ over $SO(3)$ if and only if it maximizes $\operatorname{tr}(A B^{\mathsf T})$ over $SO(3)$.
2. Let $B = U S V^{\mathsf T}$ with $U$ and $V$ orthogonal and $S = \operatorname{diag}(s_1, s_2, s_3)$, where $s_1 \ge s_2 \ge s_3 \ge 0$, and let $d = \det U \cdot \det V$, so $d \in \{1, -1\}$. Then

    $$
    A_{\mathrm{opt}} = U \operatorname{diag}(1, 1, d)\, V^{\mathsf T}
    $$

    lies in $SO(3)$ and minimizes $L$ over $SO(3)$.

A minimizer need not be unique; when it is unique is the subject of [Davenport's q method](davenport-s-q-method-and-uniqueness-in-wahba-s-problem.md) and, for two observations, of [two-vector identifiability](two-vector-identifiability-in-wahba-s-problem.md).

**Proof.** For orthogonal $A$, $\lVert A r_i \rVert = \lVert r_i \rVert = 1$, so $\lVert b_i - A r_i \rVert^2 = 2 - 2\, b_i^{\mathsf T} A r_i$, and

$$
\sum_i a_i\, b_i^{\mathsf T} A r_i = \operatorname{tr}\Big(A \sum_i a_i\, r_i b_i^{\mathsf T}\Big) = \operatorname{tr}(A B^{\mathsf T}),
$$

which gives part 1.

For part 2, a real singular value decomposition $B = U S V^{\mathsf T}$ exists, and permuting the columns of $U$ and $V$ by the same permutation orders the singular values decreasingly. Since $\det U$ and $\det V$ are $\pm 1$, $\det A_{\mathrm{opt}} = d^2 = 1$, so $A_{\mathrm{opt}} \in SO(3)$. Let $A \in SO(3)$, let $D = \operatorname{diag}(1, 1, d)$ and let $W = D\, U^{\mathsf T} A V$, an orthogonal matrix with $\det W = d^2 \det A = 1$. Then, by invariance of the trace under cyclic permutation and $D^2 = I$,

$$
\operatorname{tr}(A B^{\mathsf T}) = \operatorname{tr}(U^{\mathsf T} A V S) = \operatorname{tr}(D W S) = \operatorname{tr}(W S D) = \sum_{j=1}^{3} \sigma_j W_{jj},
$$

with $(\sigma_1, \sigma_2, \sigma_3) = (s_1, s_2, d\, s_3)$. The rotation $W$ fixes a unit vector $e$, and on the plane orthogonal to $e$ it acts as a planar rotation through some angle $\theta$, so

$$
W = \cos\theta\, I + \sin\theta\, [e]_\times + (1 - \cos\theta)\, e e^{\mathsf T},
$$

where $[e]_\times$ is the skew matrix of $e$, and $W_{jj} = \cos\theta + (1 - \cos\theta)\, e_j^2$. Using $\sum_j e_j^2 = 1$,

$$
\sum_{j} \sigma_j W_{jj} = \sum_j \sigma_j - (1 - \cos\theta)\big[e_1^2(\sigma_2 + \sigma_3) + e_2^2(\sigma_1 + \sigma_3) + e_3^2(\sigma_1 + \sigma_2)\big].
$$

Since $s_1 \ge s_2 \ge s_3 = \lvert \sigma_3 \rvert$, the sums $\sigma_2 + \sigma_3$, $\sigma_1 + \sigma_3$ and $\sigma_1 + \sigma_2$ are nonnegative, so $\operatorname{tr}(A B^{\mathsf T}) \le \sigma_1 + \sigma_2 + \sigma_3$. For $A = A_{\mathrm{opt}}$ one has $W = I$ and equality. By part 1, $A_{\mathrm{opt}}$ minimizes $L$ over $SO(3)$.

## Depends on

- [Wahba's loss function](wahba-s-loss-function.md)
- [Real singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md): the factorization $B = U S V^{\mathsf T}$ used to define $A_{\mathrm{opt}}$

## Proof depends on

- [Real singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md): existence of the factorization
- [Rotations in odd dimension fix a unit vector](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/fixed-vectors-of-orthogonal-transformations/exists-dot-product-self-eq-one-and-mul-v.md): the axis $e$ of $W$
- [Real planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/real-planar-rotation-matrices.md): the action of $W$ on the plane orthogonal to $e$
- [Rodrigues matrix of an axis-angle rotation](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/quaternion-rotation-axis-angle/rot-matrix-axis-angle.md): the axis-angle form of $W$

## Sources

- F. L. Markley, *Statistical Attitude Determination*, NASA Goddard Space Flight Center, review article, NASA Technical Reports Server document 20180000027, [NASA review](https://ntrs.nasa.gov/citations/20180000027), section "Single Frame Methods": subsection "Wahba's Problem", Eqs. (3)–(5), for $L(A) = \lambda_0 - \operatorname{tr}(A B^{\mathsf T})$, and subsection "Singular Value Decomposition Method", Eq. (24), for the optimal attitude matrix $U \operatorname{diag}[1, 1, d]\, V^{\mathsf T}$, $d = (\det U)(\det V)$, with singular values $\Sigma_{11} \ge \Sigma_{22} \ge \Sigma_{33} \ge 0$.
- F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard Space Flight Center, 1998, NASA Technical Reports Server document 19990052720, [NASA tutorial](https://ntrs.nasa.gov/citations/19990052720), section "The Optimal Solution", Eqs. (16)–(26), for the trace identity and the axis-angle maximization of $\operatorname{tr}(W S)$.
