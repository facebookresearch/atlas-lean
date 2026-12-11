# Relative bound and noncompactness of the pair potential

On $L^2(\mathbb R^6)$ write $H_0=-\Delta_{y_1}-\Delta_{y_2}$, $D(H_0)=H^2(\mathbb R^6)$, and let $V$ be the maximal multiplication operator by $-\gamma/(\sqrt2\,|y_2|)$. For every real $\gamma$, $D(H_0)\subset D(V)$ and the relative operator bound is zero: for every $a>0$ there exists $b_a\ge0$ such that $\|Vf\|_2\le a\|H_0f\|_2+b_a\|f\|_2$ on $D(H_0)$. In particular $H_0+V$ is self-adjoint and bounded below on that domain. For $\gamma\ne0$, however, $V$ is not relatively compact with respect to the full $H_0$: $V(H_0-iI)^{-1}$ is not compact.

## Depends on

- [Orthogonal coordinate split for two Coulomb particles](orthogonal-coordinate-split-for-two-coulomb-particles.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../Analysis/not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Proof depends on

- [Compact operators send weakly null sequences to norm null sequences](../../../Analysis/operator-theory/compact-and-fredholm/complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): the free resolvent commutes with center translations and so does the potential. The images of those inputs have the same nonzero norm, contradicting compactness.
- [An orthonormal sequence tends weakly to $0$](../../../Analysis/hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-apply-at-top-zero.md): as an independent check, translate a single nonzero smooth compactly supported test away from the collision set in the center direction, with disjoint supports. The normalized translates of its free-resolvent input are orthonormal.

## Expansion

Attach the lifted three-dimensional relative-bound-zero estimate in Theorem 11.1, p. 277, and the self-adjointness and lower-bound implication of Kato–Rellich (§6.1).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=288), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, discussion immediately after (11.4), p. 276, and Theorem 11.1 with proof, p. 277; definition of relative bound (6.1), p. 157, and of relative compactness (5.17), pp. 151–152.
