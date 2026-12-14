# Pure states are the rank-one density operators

Let $\mathcal{X}$ be a finite-dimensional complex Euclidean space. For every unit vector $u \in \mathcal{X}$, the operator $uu^* = |u\rangle\langle u|$ is a density operator of rank one, and every density operator on $\mathcal{X}$ of rank one equals $uu^*$ for some unit vector $u$. For unit vectors $u, v \in \mathcal{X}$, $uu^* = vv^*$ if and only if $v = \alpha u$ for some $\alpha \in \mathbb{C}$ with $\lvert \alpha \rvert = 1$.

## Depends on

- [Density matrices, pure states and reduced states](../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)

## Proof sketch

$uu^*$ is positive semidefinite with trace $u^* u = 1$ and range spanned by $u$. A density operator of rank one has, by the [spectral theorem](../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md), the form $\lambda uu^*$ for a unit vector $u$ and its only nonzero eigenvalue $\lambda$, and $\lambda = \operatorname{Tr}(\lambda uu^*) = 1$. If $v = \alpha u$ with $\lvert \alpha \rvert = 1$, then $vv^* = \lvert \alpha \rvert^2 uu^* = uu^*$. Conversely, if $uu^* = vv^*$, applying both sides to $u$ gives $u = (v^* u)\, v$, so $\lvert v^* u \rvert = 1$ and $v = \alpha u$ with $\alpha = (v^* u)^{-1}$.

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018, <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>: Section 2.1.2, "Pure states", equations (2.12) and (2.13) ("A quantum state $\rho \in \mathrm{D}(\mathcal{X})$ is said to be a pure state if it has rank equal to 1. Equivalently, $\rho$ is a pure state if there exists a unit vector $u \in \mathcal{X}$ such that $\rho = uu^*$", and "every pure state corresponds to an equivalence class of unit vectors, where $u$ and $v$ are equivalent if and only if $v = \alpha u$ for some choice of $\alpha \in \mathbb{C}$ with $\lvert \alpha \rvert = 1$").
