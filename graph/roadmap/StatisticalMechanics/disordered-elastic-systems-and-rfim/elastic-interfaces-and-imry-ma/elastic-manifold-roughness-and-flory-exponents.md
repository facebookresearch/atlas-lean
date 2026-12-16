# Elastic manifold roughness and Flory scaling exponents

Above the Larkin length in dimensions $d < 4$, a disordered elastic manifold develops anomalous self-affine roughness characterized by the roughness exponent $\zeta$ and free-energy fluctuation exponent $\theta$, linked by the statistical-tilt-symmetry scaling relation $\theta = d - 2 + 2\zeta$.

Let $d \in \{1, 2, 3\}$ and $N \ge 1$, and consider a disordered elastic manifold $u : \Lambda_L \to \mathbb{R}^N$ on a cube of linear size $L$ with elastic stiffness $\kappa > 0$ and statistically shift-invariant quenched disorder $V(x, u)$.

**Definition.**

1. (Roughness exponent $\zeta$.) The manifold has *roughness exponent* $\zeta \ge 0$ if the disorder-averaged thermal mean-squared relative displacement obeys the scaling law

$$
B(x) := \mathbb{E}\Bigl[\bigl\langle \|u(x) - u(0)\|_2^2 \bigr\rangle\Bigr] \asymp \|x\|_2^{2\zeta} \qquad \text{for } L_c \ll \|x\|_2 \ll L,
$$

where $\langle \cdot \rangle$ denotes expectation under the quenched Gibbs measure (or evaluation at the ground state at $T = 0$).

2. (Free-energy fluctuation exponent $\theta$.) The *energy fluctuation exponent* $\theta \ge 0$ governs the sample-to-sample standard deviation of the quenched free energy:

$$
\operatorname{Var}\bigl(F_{\Lambda_L, \beta, V}\bigr)^{1/2} \asymp L^{\theta} \qquad \text{as } L \to \infty.
$$

3. (STS scaling relation.) Because statistical tilt symmetry fixes the macroscopic elastic energy of a displacement of amplitude $U \sim L^{\zeta}$ over scale $L$ to scale as $\kappa L^{d - 2} U^2 \sim L^{d - 2 + 2\zeta}$, balancing elastic and disorder free-energy fluctuations yields the *STS scaling relation*

$$
\theta = d - 2 + 2\zeta.
$$

In particular, in $d = 1$ (directed polymer / elastic line), $\theta = 2\zeta - 1$ (matching the $1+1$D KPZ values $\zeta = 2/3$ and $\theta = 1/3$).

4. (Flory / Imry–Ma heuristic benchmarks.) Balancing the elastic energy $\kappa L^{d - 2} U^2$ against the root-mean-square disorder energy over volume $L^d$ gives:
   - for random-field disorder (where $\operatorname{Var}(\sum_{x \in \Lambda_L} V(x, u)) \sim L^d U$ for $N = 1$): $L^{d-2} U^2 \sim L^{d/2} U^{1/2}$, yielding the Flory random-field exponent $\zeta_{\mathrm{RF}}^{\mathrm{Flory}} = (4 - d)/3$;
   - for random-bond disorder (where $\operatorname{Var}(\sum_{x \in \Lambda_L} V(x, u)) \sim L^d U^{-N}$ upon smearing over scale $U$): $L^{d-2} U^2 \sim L^{d/2} U^{-N/2}$, yielding $\zeta_{\mathrm{RB}}^{\mathrm{Flory}} = (4 - d)/(4 + N)$.

## Depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): disordered elastic manifold Hamiltonian and quenched free energy
- [Random-bond and random-field disorder correlators](random-bond-and-random-field-correlators.md): random-bond and random-field disorder correlators
- [Statistical tilt symmetry of the elastic free energy](statistical-tilt-symmetry-elastic-free-energy.md): non-renormalization of the elastic stiffness $\kappa$ under statistical tilt symmetry
- [Larkin random-force model and the Larkin length](larkin-model-and-larkin-length.md): Larkin length $L_c$ separating flat/Larkin and nonlinear scaling regimes

## Proof depends on

None.

## Sources

- T. Giamarchi, "Disordered Elastic Media", in *Encyclopedia of Complexity and Systems Science*, Springer, 2009, pp. 2019–2038, §3.2, [doi:10.1007/978-0-387-30440-3_127](https://doi.org/10.1007/978-0-387-30440-3_127).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §2.5–2.6, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
