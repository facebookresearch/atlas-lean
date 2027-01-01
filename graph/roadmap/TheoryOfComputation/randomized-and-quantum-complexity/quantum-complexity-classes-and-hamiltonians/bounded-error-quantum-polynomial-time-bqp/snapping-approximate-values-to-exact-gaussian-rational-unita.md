# Snapping approximate values to exact Gaussian-rational unitaries

This node collects the computation of exactly unitary Gaussian-rational matrices from approximate numerical data.

The geometric core is the following stereographic snapping guarantee. A rational approximation $w$ of a unit vector in $\mathbb{R}^2$ or $\mathbb{R}^4$ is projected
stereographically from the pole opposite in sign to a largest-magnitude coordinate of $w$, and the projection is inverted exactly
over $\mathbb{Q}$. The result is an exact rational point of $S^1$ or $S^3$; an exact rational point of the sphere is returned unchanged;
and if every coordinate of $w$ is within $\delta$ of the target, the snapped point is within distance $3\delta$ of it on $S^1$ when
$\delta \le 1/4$, and within $4\delta$ on $S^3$ when $\delta \le 1/8$.

## Expansion

1. **Bit length.** For input coordinates of $O(\log(1/\varepsilon))$ bits, the snapped coordinates have $O(\log(1/\varepsilon))$ bits.
2. **Unitary encoding.** The map from a rational point of $S^1$ or $S^3$ to an exactly unitary matrix with entries in $\mathbb{Q}(i)$
   that parametrizes the target gate.
3. **Operator-norm error.** An $O(\varepsilon)$ bound on the operator-norm distance from the encoded unitary to the target gate
   when the coordinate error is at most $\varepsilon$.
4. **Running time.** Polynomial time in the input bit length for snapping and for computing the encoded unitary from the snapped point.

## Depends on

- [Stereographic snap at a given coordinate](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/stereo-snap.md)
- [Rational snapping at the first coordinate of maximal magnitude](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/snap.md)
- [Encoding a rational number](exact-gaussian-rational-quantum-gates/rat-enc-of-rat.md)
- [Encoding a Gaussian rational](exact-gaussian-rational-quantum-gates/gauss-rat-enc.md)
- [Complex matrix represented by Gaussian-rational entries](exact-gaussian-rational-quantum-gates/complex-of-grat-matrix.md)
- [Polynomial-time computability under given encodings](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time-with-encoding.md)

## Proof depends on

- [Stereographic snap lands on the unit sphere](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/sum-sq-stereo-snap.md)
- [Snapping fixes rational points of the unit sphere](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/stereo-snap-eq-self.md)
- [Snapping error on the circle](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/dist-stereo-snap-le-circle.md)
- [Snapping error on the three-sphere](../../../../NumberTheory/diophantine-approximation/stereographic-snapping-to-rational-points-of-s-1/dist-stereo-snap-le-three-sphere.md)
- [Characterization of $\mathrm{SU}(2)$](../../../../GroupTheory/linear-groups/the-special-unitary-group-su-2/mem-special-unitary-group-fin-two-iff.md)
- [Decoding a Gaussian-rational encoding](exact-gaussian-rational-quantum-gates/to-complex-gauss-rat-enc.md)
- [Exactly unitary Gaussian-rational approximations of 1- and 2-qubit gates](exactly-unitary-gaussian-rational-approximations-of-1-and-2.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §2.2 (approximate universality of gate sets; background, not a statement of this procedure). <https://arxiv.org/pdf/1907.09415v6>
