# Tight coupling of the bulk maximum for Gaussian-divisible Wigner matrices

Let $c_0\in(0,1)$ be independent of $N$. Suppose $H_N$ has the law of $\sqrt{1-c_0^2}\,W_N+c_0G_N$, where $W_N$ is a [real symmetric Wigner family with subexponential entry tails](subexponential-wigner-matrix-family.md) and $G_N$ is an independent GOE family with off-diagonal variance $1/N$. For any $0<\kappa<2$ there is a coupling of $H_N$ with a GOE matrix $\widetilde G_N$ in each dimension such that the sequence

$$
\left(\sup_{|E|<2-\kappa}\operatorname{Re}L_N^{H_N}(E)
-\sup_{|E|<2-\kappa}\operatorname{Re}L_N^{\widetilde G_N}(E)\right)_{N\ge 3}
$$

is tight, where both [log-characteristic fields](../log-characteristic-polynomial-field.md) are centered by the same deterministic semicircle term, and the two suprema are taken separately. The Hermitian version uses the corresponding complex Wigner family and GUE. This assertion concerns the **difference** under a coupling; it does not assert that either maximum separately has tight fluctuations after recentering.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)
- [Tightness on the real line](../../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Leading bulk maximum of Wigner log-characteristic polynomials](wigner-leading-log-characteristic-maximum.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Bulk transport of the Dyson interpolation observable](dyson-interpolation-bulk-transport.md)
- [Bulk eigenvalue relaxation with a log-characteristic shift](bulk-eigenvalue-relaxation-log-characteristic-shift.md)
- [Tightness of the Wigner log-characteristic field along fixed bulk paths](wigner-log-characteristic-tightness-fixed-bulk-paths.md)
- [Mesoscopic real-part maximum of Wigner log-characteristic polynomials](wigner-mesoscopic-real-log-characteristic-maximum.md)

## Informally uses

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)

## Expansion


Bourgade’s Proposition 2.11 gives the transport estimate that Bourgade–Lopatto–Zeitouni integrate over the interpolation parameter to obtain the log-field comparison (4.15), p. 188, used with event D to control event A of Proposition 4.4. The eigenvalue comparison for event B comes from the proof of Proposition 4.1, (4.4), p. 186, with the Ornstein–Uhlenbeck normalization restored: the unscaled displacement is compared with the shift divided by $e^{t/2}$. Fixed-path tightness from the proof of Corollary A.4(ii) provides the positive-height control of the initial fields in event D. The deterministic mesoscopic maximum law (1.12), p. 168, controls the boundary strips in event F, separately from the leading bulk maximum used in event G. It remains to assemble the two-sided real-axis comparison at random near-maximizing energies, control the displacement of the bulk interval and the change in semicircle centering, and record the corresponding fixed-time GUE comparison and Hermitian boundary-strip estimate.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Definition 1.1, pp. 163–164, Theorem 1.4 and the paragraph after Corollary 1.5, p. 165 (Hermitian analogue); Remark 1.12, (1.12), p. 168; Proposition 4.4 and its proof, pp. 194–198; §6.5, p. 216.
- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), 2823–2873, [DOI](https://doi.org/10.4171/JEMS/1141), read in the [author's copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf): Proposition 2.11, p. 14, and §3.1, Theorem 3.1 and Lemma 3.4, p. 15, as used in Bourgade–Lopatto–Zeitouni (4.15) and (4.5)–(4.7).
