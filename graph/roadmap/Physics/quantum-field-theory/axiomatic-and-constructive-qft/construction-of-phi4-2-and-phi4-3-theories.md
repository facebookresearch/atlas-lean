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

- [Cutoff $\phi^4$ measure in a box](cutoff-phi4-measure-in-a-box.md)
- [Osterwalder–Schrader reconstruction theorem](osterwalder-schrader-reconstruction-theorem.md)
- [Euclidean Gaussian free field measure and Wick ordering](gaussian-free-field-and-wick-ordering.md)
- [Polymer cluster expansion and Kotecký–Preiss convergence criterion](polymer-cluster-expansion-convergence.md)

## Proof depends on

- [Nelson's bound: the $\phi^4_2$ measure in a box](phi4-2-measure-in-a-box.md), for the measures in a box in dimension two
- [Osterwalder–Schrader reconstruction theorem](osterwalder-schrader-reconstruction-theorem.md)
- [Polymer cluster expansion and Kotecký–Preiss convergence criterion](polymer-cluster-expansion-convergence.md)

## Expansion

The first step of this constructive-QFT milestone, Nelson's bound for a box in $d = 2$, has [its own page](phi4-2-measure-in-a-box.md). The other steps need pages whose hypotheses are taken from the cited theorems:

- the infinite-volume $\phi^4_2$ limit at arbitrary coupling, by Dirichlet/Neumann covariance monotonicity and the Griffiths–Kelly–Sherman (GKS) / Lebowitz correlation inequalities (Glimm–Jaffe Ch. 11 & 19). First fix the boundary conditions: the measures in a box above have the covariance of the whole space, while monotonicity in $\Lambda$ by these inequalities is a statement for a Dirichlet covariance in the box with the Wick powers of the whole space. It has to be compared which of these measures the limit and the axioms OS0'–OS3 are stated for, and which infinite-volume state the theorem on the phase transition is about;
- the weak-coupling cluster expansion proving exponential clustering, OS0' linear growth, and mass gap for $\phi^4_2$ (Glimm–Jaffe–Spencer 1974);
- ultraviolet stability in $d = 3$. What does the theorem of Glimm and Jaffe (1973), which is about the Hamiltonian, imply for the partition functions $Z_{\Lambda, \kappa}$ of this page? For which cutoffs, which boxes and which normalization of $\delta m^2$ and $E$ does a bound of $\log Z_{\Lambda, \kappa}$ by a multiple of $|\Lambda|$ follow, and is it an upper bound, a lower bound or both? Which method gives it: a phase-space cell expansion, or a renormalization-group argument of the kind of Brydges, Fröhlich and Sokal?
- weak coupling in $d = 3$. For which finite-volume measures is the theorem of Feldman and Osterwalder (1976) stated, and which limits does it take, in which order? Which of OS0'–OS4, the non-Gaussianity and the mass gap are part of the theorem, and which need a further argument?

## Sources

- J. Glimm, A. Jaffe and T. Spencer, "The Wightman axioms and particle structure in the $P(\phi)_2$ quantum field model", *Annals of Mathematics* 100 (1974), 585–632. https://doi.org/10.2307/1970959, Theorem 1.1 (Wightman axioms and mass gap for weakly coupled $P(\phi)_2$).
- J. Glimm, A. Jaffe and T. Spencer, "Phase transitions for $\phi^4_2$ quantum fields", *Communications in Mathematical Physics* 45 (1975), 203–216. https://doi.org/10.1007/BF01608328, Theorem 1.1 (phase transition and symmetry breaking in $\phi^4_2$ at strong coupling).
- J. Glimm and A. Jaffe, "Positivity of the $\phi^4_3$ Hamiltonian", *Fortschritte der Physik* 21 (1973), 327–376. https://doi.org/10.1002/prop.19730210702, Theorem 1.1 (ultraviolet stability and positivity of the $\phi^4_3$ Hamiltonian).
- J. S. Feldman and K. Osterwalder, "The Wightman axioms and the mass gap for weakly coupled $(\phi^4)_3$ quantum field theories", *Annals of Physics* 97 (1976), 80–135. https://doi.org/10.1016/0003-4916(76)90223-2, Theorem 1.1 (Wightman axioms and mass gap for weakly coupled $\phi^4_3$).
- J. Glimm and A. Jaffe, *Quantum Physics: A Functional Integral Point of View*, 2nd ed., Springer, 1987. https://doi.org/10.1007/978-1-4612-4728-9, Chapters 8, 18, 19, and 23 (complete monograph construction of $\phi^4_2$ and $\phi^4_3$).
