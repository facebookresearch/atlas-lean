# Unrestricted BCC Wigner-crystal energy conjecture

Let $\Lambda_{\mathrm{BCC}}$ be the body-centered cubic Bravais lattice scaled to covolume one. Use the Epstein function with distance exponent $s$ and the pair-counting normalization

$$
 Z_\Lambda(s)=\frac12\sum_{p\in\Lambda\setminus\{0\}} |p|^{-s}
 \qquad (\operatorname{Re}s>3),
$$

and use its meromorphic continuation to evaluate $Z_\Lambda(1)$. The conjecture, in its bulk-energy form, is

$$
 e_{\mathrm{Jel}}=Z_{\Lambda_{\mathrm{BCC}}}(1).
$$

Here $e_{\mathrm{Jel}}$ is the thermodynamic energy obtained by minimizing over arbitrary finite configurations. The right-hand side is the energy of the specified unit-density lattice, not an unregularized Coulomb sum. This states the energy conjecture, not a claim about the arrangement of all minimizers.

## Depends on

- [Thermodynamic limit of classical Coulomb jellium](classical-coulomb-jellium-thermodynamic-limit.md)
- [Body-centered cubic lattice](../../part-02/reciprocal-lattices-and-brillouin-zones/body-centered-cubic.md)
- [Meromorphic continuation of the three-dimensional Epstein zeta function](three-dimensional-epstein-zeta-continuation.md)

## Proof depends on

- The upper bound $e_{\mathrm{Jel}}\le Z_{\Lambda_{\mathrm{BCC}}}(1)$, obtained via the unit-density classical uniform electron gas in Lewin–Lieb–Seiringer, §§II–III, equations (9)–(10).
- The matching lower bound for the unrestricted bulk energy; comparing only covolume-one Bravais lattices does not supply that bound.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Floating Wigner crystal with no boundary charge fluctuations*, Phys. Rev. B **100** (2019), 035127, §II, the conjecture immediately after equation (2), <https://doi.org/10.1103/PhysRevB.100.035127>.
- Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015), 255–306, §§2.5–2.6, <https://doi.org/10.4171/EMSS/13>.
- C. B. Muratov and M. Novaga, *BCC optimality for the three-dimensional Coulomb lattice energy*, arXiv:2610.29732v1 (2026), §1, equations (2), (7)–(10), and Theorem 1, <https://arxiv.org/abs/2610.29732v1>. Their $E(\Lambda,1/2)$ is twice $Z_\Lambda(1)$ here. The preprint's comparison is restricted to Bravais lattices.
