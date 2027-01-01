# Moments of the matrix elements of a Haar-random projection

The matrix elements, in a fixed orthonormal basis, of the projection onto a Haar-random subspace of dimension $s$ in $\mathbb C^S$ have explicit first and second moments: the diagonal elements average to $s/S$ and the off-diagonal ones have mean square equal to $s(S-s)/(S(S^2-1))$.

Let $2 \le S$ and $1 \le s \le S$ be integers, $\varphi_1, \dots, \varphi_S$ an orthonormal basis of $\mathbb C^S$ and $P_0$ the orthogonal projection onto a fixed subspace of dimension $s$. Let $U$ be distributed according to the Haar probability measure on the unitary group $U(S)$, and let $P = U P_0 U^*$. For $s = S$ we have $P = I$. For $s < S$ the range of $P$ is the first subspace of a decomposition drawn from the [unitarily invariant distribution of orthogonal decompositions](../../../../MeasureTheory/haar-measure/unitarily-invariant-distribution-of-orthogonal-decompositions.md) with dimensions $(s, S - s)$. Write $e_{\rho\sigma} = \langle \varphi_\rho, P \varphi_\sigma \rangle$. Then for every $\rho$

$$
\mathbb E[e_{\rho\rho}] = \frac{s}{S}, \qquad \mathbb E[e_{\rho\rho}^2] = \frac{s (s + 1)}{S (S + 1)}, \qquad \mathbb E\Big[\Big(e_{\rho\rho} - \frac{s}{S}\Big)^2\Big] = \frac{s (S - s)}{S^2 (S + 1)},
$$

and for every $\rho \neq \sigma$

$$
\mathbb E\big[|e_{\rho\sigma}|^2\big] = \frac{s (S - s)}{S (S^2 - 1)} .
$$

## Depends on

- [Unitarily invariant distribution of orthogonal decompositions](../../../../MeasureTheory/haar-measure/unitarily-invariant-distribution-of-orthogonal-decompositions.md)

## Proof depends on

- [Beta law of the partial mass of a uniform point on the complex sphere](beta-law-of-partial-mass-on-the-complex-sphere.md)

## Sources

- J. von Neumann, "Proof of the ergodic theorem and the H-theorem in quantum mechanics", translated by R. Tumulka, *The European Physical Journal H* 35 (2010), 201–237; arXiv:1003.2133v2, Appendix A.3, Eqs. (142)–(149) (the translation's numbering), using that each column of a Haar-random unitary is uniform on the unit sphere and that $P^2 = P$; the same values appear in §2.4, Eq. (95). [doi:10.1140/epjh/e2010-00008-5](https://doi.org/10.1140/epjh/e2010-00008-5)
- J. von Neumann, "Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik", *Zeitschrift für Physik* 57 (1929), 30–70. [doi:10.1007/BF01339852](https://doi.org/10.1007/BF01339852)
