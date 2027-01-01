# Ambient-isotopy invariance of the writhe-normalized Kauffman polynomial

Normalizing the Kauffman bracket by $(-A^3)^{-w(D)}$ cancels the Reidemeister I framing factor and produces an ambient-isotopy invariant $f_L(A) \in \mathbb{Z}[A, A^{-1}]$ of oriented links.

For any nonempty oriented link diagram $D$ representing an oriented smooth link $L$ in $\mathbb{R}^3$, define

$$
f_D(A) = (-A^3)^{-w(D)} \langle D \rangle_A \in \mathbb{Z}[A, A^{-1}].
$$

Then $f_D(A)$ is unchanged by planar isotopy and by all oriented Reidemeister moves R1, R2, and R3; by Reidemeister's theorem, $f_L(A) := f_D(A)$ depends only on the oriented ambient-isotopy class of $L$.

Equivalently, in the $q$-variable normalization used in Khovanov homology,

$$
\widehat{J}_D(q) = (-1)^{n_-(D)} q^{n_+(D) - 2n_-(D)} \langle D \rangle_q \in \mathbb{Z}[q, q^{-1}]
$$

is invariant under all three Reidemeister moves and satisfies $\widehat{J}_D(q) = (q + q^{-1}) f_D(A)$ under the substitution $A^{-2} = -q$.

## Depends on

- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)
- [Kauffman bracket state-sum polynomial](kauffman-bracket-polynomial.md)
- [Oriented Reidemeister moves](oriented-reidemeister-moves.md)
- [Isotopy of parametrized links](../knots-links-and-ambient-isotopy/isotopic-2.md)

## Proof depends on

- [Regular-isotopy invariance and framing behavior of the Kauffman bracket](kauffman-bracket-regular-isotopy-invariance.md)
- [Crossing counts and writhe under Reidemeister moves](reidemeister-crossing-counts-and-writhe.md)
- [Reidemeister's theorem for oriented links](reidemeister-theorem-for-oriented-links.md)

## Sources

- L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), no. 3, 395-407, Theorem 2.6, [doi:10.1016/0040-9383(87)90009-7](https://doi.org/10.1016/0040-9383(87)90009-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
