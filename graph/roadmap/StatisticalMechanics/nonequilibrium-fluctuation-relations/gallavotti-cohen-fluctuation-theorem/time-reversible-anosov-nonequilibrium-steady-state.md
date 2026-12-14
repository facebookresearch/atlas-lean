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

- [Anosov diffeomorphism of a compact connected manifold](anosov-diffeomorphism.md).
- [Topological transitivity of a dynamical system](topological-transitivity.md).
- [Topological mixing of a dynamical system](topological-mixing.md).
- [SRB measure on an attractor](srb-measure-on-an-attractor.md).

## Proof depends on

- [Sinai–Ruelle–Bowen theorem for Axiom A attractors](../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/sinai-ruelle-bowen-theorem-for-axiom-a-attractors.md), for existence and uniqueness of the SRB measure on a topologically mixing Axiom A attractor.
- The weak-limit statement discussed in Ruelle, arXiv copy chao-dyn/9812032v1, Chapter 2, Section 4, equation (10) and the subsequent mixing-attractor statement.
- A stated result giving the phase-space contraction sign reversal under the isometric time-reversal relation.

## Expansion

The definition pages under Depends on supply the Anosov diffeomorphism, topological transitivity, topological mixing, and SRB defining conditions. The attractor and basic-set prerequisites of the SRB page remain open.

The linked [Sinai–Ruelle–Bowen theorem for Axiom A attractors](../../../Dynamics/smooth-dynamics/bifurcations-and-chaotic-attractors/sinai-ruelle-bowen-theorem-for-axiom-a-attractors.md) gives existence and uniqueness for a $C^2$ diffeomorphism with a topologically mixing Axiom A attractor. Still open: a stated result that the whole manifold of a topologically mixing $C^{1+\alpha}$ Anosov diffeomorphism is such an attractor in the setting used here, and the discrete-time, unaveraged convergence of $\Phi_*^n m$ for normalized Riemannian volume used above; the continuous-time averaged formula (10) alone does not supply that statement.

Give a separate result for $\sigma(i\Phi(x))=-\sigma(x)$ under the stated isometric involution hypothesis. Locate source statements supporting the precise whole-volume contraction normalization and the symmetric integer window used above; Gallavotti–Cohen, arXiv copy chao-dyn/9501015v1, Section 2(A), uses a contraction rate per degree of freedom. Keep the dense-orbit definition of topological transitivity separate from Gallavotti–Cohen's density-of-stable-and-unstable-manifolds formulation unless a sourced equivalence is provided.

## Sources

- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, §§2–3, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860).
- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", *Journal of Statistical Physics* 95 (1999), 393–468, §3, [doi:10.1023/A:1004593915069](https://doi.org/10.1023/A:1004593915069).
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", arXiv copy [chao-dyn/9501015v1](https://arxiv.org/abs/chao-dyn/9501015v1), Section 2, the Anosov-system paragraph and properties (A) and (B), for dissipation, entropy-production terminology, and reversibility.
- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", arXiv copy [chao-dyn/9812032v1](https://arxiv.org/abs/chao-dyn/9812032v1), Chapter 2, Sections 2–4, especially Section 4, first paragraph, equation (10), and the final mixing-attractor statement.
