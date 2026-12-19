# Simultaneous diagonalization theorem

Let $E$ be a finite-dimensional inner product space
over the real or the complex numbers, and let $A$ and $B$ be symmetric linear operators on $E$:
$\langle Ax, y\rangle = \langle x, Ay\rangle$ and $\langle Bx, y\rangle = \langle x, By\rangle$
for all $x, y \in E$. Then $A$ and $B$ commute if and only if there is an orthonormal basis of $E$
of common eigenvectors of $A$ and $B$, that is, an orthonormal basis with respect to which both $A$
and $B$ are diagonal.

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge University Press, 2000, Theorem 2.2, p. 77, which states the complex case, for Hermitian operators; the real case is derived here. Formalized by Axiomatic AI as `LinearMap.IsSymmetric.commute_iff_exists_orthonormalBasis_forall_apply_eq_smul` in `AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band small).
