# The common-zero criterion for null tangent vectors

**Lemma (Atiyah–Dunajski–Mason, §3.3).** Let $Z$ be a complex three-manifold and $M$ a complex four-manifold parametrizing a complete holomorphic family of embedded rational curves $C_x\subset Z$, with $M$ the local moduli space of their embedded deformations. Suppose $N_{C_x/Z}\cong\mathcal{O}(1)\oplus\mathcal{O}(1)$, where $\mathcal{O}(1)$ is the degree-one line bundle on $C_x$. Under the Kodaira–Spencer identification $T_xM\cong H^0(C_x,N_{C_x/Z})$, the vectors whose sections vanish somewhere on $C_x$ form the null cone of a holomorphic conformal structure on $M$.

In a chosen identification $C_x\cong\mathbb{CP}^1$ and splitting of $N_{C_x/Z}$, write a section as $(a_0\lambda_0+a_1\lambda_1,\, b_0\lambda_0+b_1\lambda_1)$, where $a_0,a_1,b_0,b_1\in\mathbb{C}$ and $[\lambda_0:\lambda_1]$ are homogeneous coordinates. A common projective zero exists exactly when the coefficient matrix has a nonzero kernel, so the null cone is cut out by

$$
a_0b_1-a_1b_0=0.
$$

The polarized quadratic form pairs $a_0$ with $b_1$ and $a_1$ with $b_0$, and is non-degenerate. Changes of splitting or homogeneous coordinates multiply the coefficient matrix on the left or right by an invertible matrix, so they change the determinant only by a nonzero scalar. In local holomorphic choices these factors are nowhere-zero holomorphic functions, giving the same conformal structure on overlaps.

## Depends on

- [Tangent sections of the Kodaira twistor-line family](kodaira-twistor-line-tangent-sections.md)

## Sources

- M. Atiyah, M. Dunajski and L. J. Mason, “Twistor theory at fifty: from contour integrals to twistor strings”, Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, §3.3, displayed tangent-space isomorphism and the paragraph immediately following it, p. 13 (the common-zero quadratic condition). https://doi.org/10.1098/rspa.2017.0530
