# Relative bound and noncompactness of the pair potential

On $L^2(\mathbb R^6)$ write $H_0=-\Delta_{y_1}-\Delta_{y_2}$, $D(H_0)=H^2(\mathbb R^6)$, and let $V$ be the maximal multiplication operator by $-\gamma/(\sqrt2\,|y_2|)$. For every real $\gamma$, $D(H_0)\subset D(V)$ and the relative operator bound is zero: for every $a>0$ there exists $b_a\ge0$ such that $\|Vf\|_2\le a\|H_0f\|_2+b_a\|f\|_2$ on $D(H_0)$. In particular $H_0+V$ is self-adjoint and bounded below on that domain. For $\gamma\ne0$, however, $V$ is not relatively compact with respect to the full $H_0$: $V(H_0-iI)^{-1}$ is not compact.

## Depends on

- [Orthogonal coordinate split for two Coulomb particles](orthogonal-coordinate-split-for-two-coulomb-particles.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../../Analysis/not-yet-classified/finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Proof depends on

- [Compact operators send weakly null sequences to norm null sequences](../../../Analysis/operator-theory/compact-and-fredholm/complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md): $V(H_0-iI)^{-1}$ sends these normalized inputs to the corresponding translates of $Vf$, divided by the same norm. For $\gamma\ne0$ their common positive norm rules out compactness.
- [An orthonormal sequence tends weakly to $0$](../../../Analysis/hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-apply-at-top-zero.md): start with a smooth compactly supported $f$ already supported away from $y_2=0$, with $Vf\ne0$. Translate $(H_0-iI)f$ in the center coordinate to get disjoint supports; after division by their common norm these inputs are orthonormal.
- [Potentials of at most three coordinates have relative bound zero](kato-relative-bound-for-potentials-of-few-coordinates.md)
- [Kato–Rellich theorem](../../../Analysis/operator-theory/symmetric-and-closed-unbounded-operators/kato-rellich-theorem.md)
- [Self-adjointness of the free Laplacian](../../../Analysis/operator-theory/integral-and-multiplication/free-laplacian/self-adjointness-of-the-free-laplacian.md)

## Expansion

- Prove that $v(z)=-\gamma/(\sqrt2\,|z|)$ on $\mathbb R^3$ is the sum of a square-integrable function and an essentially bounded function vanishing at infinity: its restriction to the unit ball is square-integrable, and off the unit ball it is bounded and tends to $0$ at infinity.
- Prove that $H_0\ge0$ on $H^2(\mathbb R^6)$: under the Fourier transform it is multiplication by $|p|^2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=288), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.1, discussion immediately after (11.4), p. 276, and Theorem 11.1 with proof, p. 277; definition of relative bound (6.1), p. 157, and of relative compactness (5.17), pp. 151–152. Teschl states the failure of relative compactness and notes the absence of decay along the free center; the disjoint-translate test is an independent verification. For the perturbation implication see Theorem 6.4, p. 159.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., online edition (SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917), read; published as AMS Graduate Studies in Mathematics 157, 2014.
