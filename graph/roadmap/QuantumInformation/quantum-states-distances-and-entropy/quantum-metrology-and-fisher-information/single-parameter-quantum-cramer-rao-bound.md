# Single-parameter quantum Cramér–Rao bound

Every locally unbiased estimator $\hat{\theta}$ of $\theta$ from $M \ge 1$ copies of $\rho_\theta$, with any measurement, obeys the quantum Cramér–Rao bound $\operatorname{Var}_\theta(\hat{\theta}) \ge \frac{1}{M F_Q(\rho_\theta)}$.

Let $\rho_\theta$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ family of density operators on a positive finite-dimensional Hilbert space $\mathcal{H}$ with $F_Q(\rho_\theta) > 0$.

For every integer $M \ge 1$, every POVM $\{E_y\}$ on $\mathcal{H}^{\otimes M}$ (even allowing collective entangled measurements across all $M$ copies), and every real-valued estimator $\hat{\theta}(y)$ that is locally unbiased at $\theta$ ($\mathbb{E}_\theta[\hat{\theta}] = \theta$ and $\partial_\theta \mathbb{E}_\theta[\hat{\theta}] = 1$),

$$
\operatorname{Var}_\theta(\hat{\theta}) \ge \frac{1}{M\, F_Q(\rho_\theta)}.
$$

## Proof sketch

The outcome law of any POVM on $\rho_\theta^{\otimes M}$ has classical Fisher information at most $F_Q(\rho_\theta^{\otimes M})$ by the Braunstein–Caves bound, and $F_Q(\rho_\theta^{\otimes M}) = M F_Q(\rho_\theta)$ by additivity. The classical Cramér–Rao bound for that outcome law then gives the claim.

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Cramér–Rao inequality](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Proof depends on

- [Braunstein–Caves bound: classical Fisher information is at most quantum Fisher information](braunstein-caves-fisher-information-bound.md)
- [Additivity of quantum Fisher information on tensor products](convexity-and-additivity-of-quantum-fisher-information.md)
- [Cramér–Rao inequality](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Sources

- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (7)–(13). <https://doi.org/10.1103/PhysRevLett.72.3439>
- C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, 1976, Chapter VIII, Section 4.
