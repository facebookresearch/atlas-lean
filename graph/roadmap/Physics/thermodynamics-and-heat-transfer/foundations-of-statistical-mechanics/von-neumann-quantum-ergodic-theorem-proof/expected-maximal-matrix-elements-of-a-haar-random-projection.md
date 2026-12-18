# Expected maximal matrix elements of a Haar-random projection

For the projection onto a Haar-random subspace whose dimension lies between a large multiple of $\log D$ and a small fraction of $D$, the expected largest squared off-diagonal matrix element in a fixed basis is at most $\log D / D$, and the expected largest squared deviation of a diagonal element from $d/D$ is at most $9 d \log D / D^2$.

There is a universal constant $C_1 > 1$ with the following property. Let $D$ and $d$ be natural numbers with $C_1 \log D < d < D / C_1$, where $\log$ is the natural logarithm, let $\varphi_1, \dots, \varphi_D$ be an orthonormal basis of $\mathbb C^D$, and let $P$ be the projection onto the first subspace of a decomposition drawn from the [unitarily invariant distribution of orthogonal decompositions](../../../../MeasureTheory/haar-measure/unitarily-invariant-distribution-of-orthogonal-decompositions.md) with dimensions $(d, D - d)$. Then

$$
\mathbb E\Big[\max_{\alpha \neq \beta} |\langle \varphi_\alpha, P \varphi_\beta \rangle|^2\Big] \le \frac{\log D}{D}, \qquad \mathbb E\Big[\max_{\alpha} \Big(\langle \varphi_\alpha, P \varphi_\alpha \rangle - \frac{d}{D}\Big)^2\Big] \le \frac{9 d \log D}{D^2}.
$$

## Depends on

- [Unitarily invariant distribution of orthogonal decompositions](../../../../MeasureTheory/haar-measure/unitarily-invariant-distribution-of-orthogonal-decompositions.md)

## Proof depends on

- [Moments of the matrix elements of a Haar-random projection](moments-of-matrix-elements-of-a-haar-random-projection.md)
- [Beta law of the partial mass of a uniform point on the complex sphere](beta-law-of-partial-mass-on-the-complex-sphere.md)

## Expansion

This node is to be broken down. Beyond [the moments of the matrix elements](moments-of-matrix-elements-of-a-haar-random-projection.md), a good expansion adds pages for: a tail bound for the diagonal elements $\langle \varphi_\alpha, P \varphi_\alpha \rangle$ of a Haar-random projection, from [the beta law of the partial mass](beta-law-of-partial-mass-on-the-complex-sphere.md), with a union bound over the $D$ basis vectors; and a tail bound for the off-diagonal elements. Von Neumann's estimates for these steps (Appendix A.4–A.5 of the translation) are carried out under the asymptotic assumptions $1 \ll d_\nu \ll D$ with Stirling approximations, so each step needs a settling source with explicit inequalities. A good expansion also adds a concentration inequality on the unitary group or the unit sphere strong enough to bound all $D^2$ matrix elements at once, which is where $\log D$ enters through a union bound; and the constant $C_1$, which is universal but not explicit in the source.

## Remarks

See also on main: [Lévy's lemma concentration for Haar-random pure quantum states](../../../../QuantumInformation/quantum-states-distances-and-entropy/quantum-learning-tomography-and-barren-plateaus/levy-lemma-concentration-for-haar-random-states.md).

## Sources

- S. Goldstein, J. L. Lebowitz, C. Mastrodonato, R. Tumulka and N. Zanghì, "Normal typicality and von Neumann's quantum ergodic theorem", *Proceedings of the Royal Society A* 466 (2010), 3203–3224, read in [arXiv:0907.0108v3](https://arxiv.org/abs/0907.0108v3) (not checked against the published text): Lemma 4, p. 13, Eqs. (46)–(48), which the paper attributes to von Neumann 1929, with the matrix elements of the projection written as sums over a Haar-random unitary in Eq. (45), p. 12. [doi:10.1098/rspa.2009.0635](https://doi.org/10.1098/rspa.2009.0635)
- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, Appendix A.4–A.5 (the translation's numbering). [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
