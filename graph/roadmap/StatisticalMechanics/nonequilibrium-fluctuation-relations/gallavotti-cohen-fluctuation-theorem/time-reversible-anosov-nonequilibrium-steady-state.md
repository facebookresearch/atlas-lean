# Time-reversible Anosov dynamical system and entropy production rate

A time-reversible dissipative transitive Anosov diffeomorphism $(M, \Phi, i)$ models a deterministic thermostatted nonequilibrium steady state via its SRB measure $\mu_+$ and phase-space contraction rate $\sigma(x) = -\log |\det D\Phi(x)|$.

Let $M$ be a compact connected $C^\infty$ Riemannian manifold and let $\Phi : M \to M$ be a $C^2$ topologically mixing (transitive) Anosov diffeomorphism.

1. **Time-reversal symmetry.** The system $(M, \Phi, i)$ is *time-reversible* if there exists a $C^2$ isometric involution $i : M \to M$ ($i^2 = \mathrm{id}$) conjugating $\Phi$ to its inverse:

$$
i \circ \Phi = \Phi^{-1} \circ i.
$$

2. **Phase-space contraction rate and SRB steady state.** Define the instantaneous phase-space volume contraction rate $\sigma : M \to \mathbb{R}$ by

$$
\sigma(x) = -\log \big|\det D\Phi(x)\big|.
$$

Time-reversibility implies $\sigma(i \Phi(x)) = -\sigma(x)$. Let $\mu_+$ be the unique Sinai–Ruelle–Bowen (SRB) probability measure of $(M, \Phi)$ (the weak limit of forward iterates $\Phi_*^n m$ of normalized Riemannian volume $m$). The system is *dissipative* if the steady-state average phase-space contraction rate is strictly positive:

$$
\langle \sigma \rangle_+ := \int_M \sigma(x)\, d\mu_+(x) > 0.
$$

3. **Dimensionless time-averaged entropy production.** For an integer window length $\tau \ge 1$, the symmetric finite-time averaged entropy production is

$$
p_\tau(x) = \frac{1}{\tau\, \langle \sigma \rangle_+} \sum_{k = -\lfloor \tau/2 \rfloor}^{\lceil \tau/2 \rceil - 1} \sigma\big(\Phi^k(x)\big).
$$

## Depends on

- [Anosov diffeomorphism of a compact connected manifold](anosov-diffeomorphism.md)
- [Topological transitivity of a dynamical system](topological-transitivity.md)
- [Topological mixing of a dynamical system](topological-mixing.md)
- [SRB measure on an attractor](srb-measure-on-an-attractor.md)

## Proof depends on

- [Sinai–Ruelle–Bowen theorem for Axiom A attractors](../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/sinai-ruelle-bowen-theorem-for-axiom-a-attractors.md)

## Expansion

- Define Axiom A diffeomorphisms (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2, Section 3).
- Define attractors of an Axiom A diffeomorphism (Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2, Section 3).
- Prove that a topologically mixing $C^{1+\alpha}$ Anosov diffeomorphism of a compact connected manifold satisfies Axiom A (not covered in Ruelle, arXiv copy chao-dyn/9812032v1, or Gallavotti and Cohen, arXiv copy chao-dyn/9501015v1).
- Prove that for a topologically mixing $C^{1+\alpha}$ Anosov diffeomorphism of a compact connected manifold the whole manifold is a topologically mixing attractor (not covered in Ruelle, arXiv copy chao-dyn/9812032v1, or Gallavotti and Cohen, arXiv copy chao-dyn/9501015v1).
- Prove that for a topologically mixing attractor the push-forwards $\Phi_*^n m$ of an absolutely continuous probability measure $m$ supported in its basin converge weakly to the SRB measure (used without proof in Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2, Section 4, after (10), citing Sinai, Ruelle, and Bowen and Ruelle).
- Prove that $a_\tau(x)=-a_\tau(ix)$ for the phase-space contraction $a_\tau$ averaged over time $\tau$ of a reversible system with time-reversal isometry $i$ (Gallavotti and Cohen, arXiv copy chao-dyn/9501015v1, Section 7, (7.5)).

## Sources

- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, §§2–3, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860).
- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", *Journal of Statistical Physics* 95 (1999), 393–468, §3, [doi:10.1023/A:1004593915069](https://doi.org/10.1023/A:1004593915069).
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", arXiv copy [chao-dyn/9501015v1](https://arxiv.org/abs/chao-dyn/9501015v1), Section 2.
- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", arXiv copy [chao-dyn/9812032v1](https://arxiv.org/abs/chao-dyn/9812032v1), Chapter 2, Sections 2–4.
