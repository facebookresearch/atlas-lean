# Nonperturbative construction of $\phi^4_2$ and $\phi^4_3$ quantum field theories

For positive bare mass $m > 0$ and weak quartic coupling $\lambda > 0$, the renormalized interacting Euclidean measures for $\phi^4_2$ and $\phi^4_3$ admit non-Gaussian infinite-volume limits obeying all Osterwalder–Schrader and Wightman axioms.

Fix bare mass $m > 0$ and quartic coupling $\lambda > 0$. For a bounded rectangular box $\Lambda \subset \mathbb{R}^d$ ($d \in \{2, 3\}$) and ultraviolet cutoff scale $\kappa > 0$, consider the interacting finite-volume Euclidean probability measure on $\mathcal{S}'(\mathbb{R}^d)$:

$$
d\nu_{\Lambda, \kappa}(\phi) = \frac{1}{Z_{\Lambda, \kappa}} \exp\!\left(-V_{\Lambda, \kappa}(\phi)\right) d\mu_C(\phi),
$$

where $d\mu_C$ is the massive Gaussian free field measure with covariance $C = (-\Delta + m^2)^{-1}$ and the renormalized interaction potential $V_{\Lambda, \kappa}$ is:

- in $d = 2$, Wick ordering alone removes all ultraviolet divergences:

$$
V_{\Lambda, \kappa}(\phi) = \lambda \int_\Lambda :\!\phi_\kappa(x)^4\!:_C\, dx;
$$

- in $d = 3$, two-loop mass and vacuum counterterms $\delta m^2(\lambda, \kappa) = O(\lambda^2 \log \kappa)$ and $E(\lambda, \kappa)$ are required:

$$
V_{\Lambda, \kappa}(\phi) = \int_\Lambda \left(\lambda :\!\phi_\kappa^4\!:_C + \frac{1}{2}\delta m^2(\lambda, \kappa) :\!\phi_\kappa^2\!:_C + E(\lambda, \kappa)\right) dx.
$$

**Theorem (Glimm–Jaffe 1973; Glimm–Jaffe–Spencer 1974; Feldman–Osterwalder 1976).**

1. **$\phi^4_2$:** For all $\lambda > 0$ and $m > 0$, $\exp(-V_{\Lambda, \kappa})$ is uniformly bounded in $L^p(d\mu_C)$ as $\kappa \to \infty$ (converging in $L^p$ to $\exp(-V_\Lambda)$) for every $p < \infty$ (Nelson's hypercontractive semiboundedness), yielding finite-volume measures $d\nu_\Lambda$ whose infinite-volume limit $\Lambda \nearrow \mathbb{R}^2$ exists and obeys OS0'–OS3. At large $\lambda / m^2$, $\phi^4_2$ exhibits a phase transition where the symmetric infinite-volume state fails clustering OS4 (Glimm–Jaffe–Spencer 1975); at weak coupling ($\lambda / m^2$ sufficiently small), the unique infinite-volume measure obeys all axioms OS0'–OS4 and reconstructs a non-Gaussian Wightman QFT with a positive mass gap.
2. **$\phi^4_3$:** With the mass and vacuum counterterms $\delta m^2(\lambda, \kappa)$ and $E(\lambda, \kappa)$, ultraviolet stability holds for all $\lambda > 0$ (Glimm–Jaffe 1973), and at weak coupling ($\lambda / m > 0$ sufficiently small) the infinite-volume limit $\Lambda \nearrow \mathbb{R}^3$ exists, is non-Gaussian, obeys all Osterwalder–Schrader axioms OS0'–OS4, and reconstructs a relativistic Wightman QFT with a positive mass gap.

## Depends on

- [Osterwalder–Schrader reconstruction theorem](osterwalder-schrader-reconstruction-theorem.md)
- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md)
- [Polymer cluster expansion and Kotecký–Preiss convergence criterion](polymer-cluster-expansion-convergence.md)

## Proof depends on

- [Osterwalder–Schrader reconstruction theorem](osterwalder-schrader-reconstruction-theorem.md)
- [Polymer cluster expansion and Kotecký–Preiss convergence criterion](polymer-cluster-expansion-convergence.md)

## Expansion

Break this constructive-QFT milestone into: (1) Nelson's hypercontractive lower bound proving $\exp(-\lambda \int_\Lambda :\phi^4:_C) \in L^p(d\mu_C)$ in $d = 2$ (Glimm–Jaffe §8.6); (2) Dirichlet/Neumann covariance monotonicity and the Griffiths–Kelly–Sherman (GKS) / Lebowitz correlation inequalities giving the infinite-volume $\phi^4_2$ limit at arbitrary coupling (Glimm–Jaffe Ch. 11 & 19); (3) weak-coupling cluster expansion proving exponential clustering, OS0' linear growth, and mass gap for $\phi^4_2$ (Glimm–Jaffe–Spencer 1974); (4) $d = 3$ phase-space cell expansion and renormalization-group / Brydges–Fröhlich–Sokal counterterm cancellation proving uniform ultraviolet stability $\log Z_{\Lambda, \kappa} = O(|\Lambda|)$ (Glimm–Jaffe 1973); and (5) Feldman–Osterwalder (1976) weak-coupling cluster expansion verifying OS0'–OS4 and non-Gaussianity for $\phi^4_3$.

## Sources

- J. Glimm, A. Jaffe and T. Spencer, "The Wightman axioms and particle structure in the $P(\phi)_2$ quantum field model", *Annals of Mathematics* 100 (1974), 585–632. https://doi.org/10.2307/1970959, Theorem 1.1 (Wightman axioms and mass gap for weakly coupled $P(\phi)_2$).
- J. Glimm, A. Jaffe and T. Spencer, "Phase transitions for $\phi^4_2$ quantum fields", *Communications in Mathematical Physics* 45 (1975), 203–216. https://doi.org/10.1007/BF01608328, Theorem 1.1 (phase transition and symmetry breaking in $\phi^4_2$ at strong coupling).
- J. Glimm and A. Jaffe, "Positivity of the $\phi^4_3$ Hamiltonian", *Fortschritte der Physik* 21 (1973), 327–376. https://doi.org/10.1002/prop.19730210702, Theorem 1.1 (ultraviolet stability and positivity of the $\phi^4_3$ Hamiltonian).
- J. S. Feldman and K. Osterwalder, "The Wightman axioms and the mass gap for weakly coupled $(\phi^4)_3$ quantum field theories", *Annals of Physics* 97 (1976), 80–135. https://doi.org/10.1016/0003-4916(76)90223-2, Theorem 1.1 (Wightman axioms and mass gap for weakly coupled $\phi^4_3$).
- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, Chapters 8, 18, 19, and 23 (complete monograph construction of $\phi^4_2$ and $\phi^4_3$).
