# Finite matrices for the joint orbital equations

For every integer $k\ge 0$, the operators $L^2=L_1^2+L_2^2+L_3^2$ and $L_3$ preserve the space $\mathcal D_k$ of polynomial Gaussians on $\mathbb R^3$ whose polynomial factor has total degree at most $k$. Here the $L_j$ are the orbital components in units $\hbar=1$.

Their restrictions admit finite matrices in a common basis: there is an ordered basis $B$ of $\mathcal D_k$ of finite length $n$ and there are $n\times n$ complex matrices $A,C$ such that, writing $[\psi]_B$ for the coordinate column of $\psi$,

$$
[L^2\psi]_B=A[\psi]_B,\qquad [L_3\psi]_B=C[\psi]_B
\qquad(\psi\in\mathcal D_k).
$$

In these coordinates the joint weight equations for $\ell\in\mathbb R$, $\ell\ge 0$, and $m\in\mathbb Z$ read $Av=\ell(\ell+1)v$ and $Cv=mv$, with $v=[\psi]_B$.

## Depends on

- [Orbital weights on polynomial Gaussians](orbital-weights-on-polynomial-gaussians.md)
- [Polynomial Gaussians of bounded total degree](polynomial-gaussians-of-bounded-total-degree.md)
- [Invariant subspace of a linear operator](../../../LinearAlgebra/linear-maps-and-duality/invariant-subspace.md)
- [Restriction to an invariant subspace](../../../LinearAlgebra/linear-maps-and-duality/restriction-to-an-invariant-subspace.md)
- [Basis of a vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Orbital components preserve the degree bound](orbital-components-preserve-the-degree-bound.md)
- [Finite dimension of the Gaussian span](finite-dimension-of-the-gaussian-span.md)
- [Existence of a finite basis in finite dimension](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=223), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.2, p. 211, definition before (8.24), invariance and finite matrices immediately after (8.24), and the joint equations and weight conventions at (8.25).
- Mathlib v4.36.0, [`LinearMap.toMatrix_mulVec_repr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L669-L674): the coordinate convention for a linear map, checked with `#print axioms`.
