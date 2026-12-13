# Statistical tilt symmetry of the elastic free energy

When the quenched pinning potential is statistically shift-invariant modulo per-site additive constants in the displacement variable, imposing a linear boundary tilt $w \cdot x$ shifts the disorder-averaged free energy solely by the deterministic elastic energy of the tilt.

Let $d \ge 1$, $N \ge 1$, $\kappa > 0$, $\beta > 0$, and let $\Lambda = \prod_{j=1}^d \{1, \dots, L_j\} \subset \mathbb{Z}^d$ be a finite nonempty box with exterior boundary $\partial \Lambda$. Let $n_j(\Lambda)$ denote the number of nearest-neighbor edges in $E(\Lambda)$ parallel to the $j$-th coordinate vector $e_j$ (for a cube $L_1 = \dots = L_d = L$ with Dirichlet boundary on all faces, $n_j(\Lambda) = |E_{\mathrm{dir}}(\Lambda)| := L^{d-1}(L + 1)$ is independent of $j$). Let $V : \Lambda \times \mathbb{R}^N \to \mathbb{R}$ be a random potential whose law is invariant under deterministic site-dependent height shifts modulo per-site zero-mean configuration-independent constants: for every deterministic field $a : \Lambda \to \mathbb{R}^N$, there exist random scalars $(C_a(x; V))_{x \in \Lambda}$ with $\mathbb{E}[|C_a(x; V)|] < \infty$ and $\mathbb{E}[C_a(x; V)] = 0$ (identically $0$ for stationary random-bond potentials, and $C_a(x; V) = V(x, a(x)) - V(x, 0)$ for site-independent stationary-increment random-field potentials) such that $\widetilde{V}(x, u) := V(x, u + a(x)) - C_a(x; V)$ has the same joint law as $V$. Assume $\mathbb{E}[|F_{\Lambda, \beta, V}^{\eta}|] < \infty$ for every linear boundary condition $\eta_w(y) = w y$ ($w \in \mathbb{R}^{N \times d}$).

**Theorem (Statistical Tilt Symmetry).** For every linear tilt matrix $w \in \mathbb{R}^{N \times d}$, let $\eta_w(y) = w y$ on $\partial \Lambda$. Then the disorder-averaged free energy satisfies the exact identity

$$
\mathbb{E}\bigl[F_{\Lambda, \beta, V}^{\eta_w}\bigr] - \mathbb{E}\bigl[F_{\Lambda, \beta, V}^{0}\bigr] = \frac{\kappa}{2} \sum_{j = 1}^{d} \|w e_j\|_2^2\, n_j(\Lambda)
$$

(which simplifies on a cube $\Lambda_L = \{1, \dots, L\}^d$ to $\frac{\kappa}{2} \|w\|_F^2\, |E_{\mathrm{dir}}(\Lambda_L)|$ with $\|w\|_F^2 = \sum_{j=1}^d \|w e_j\|_2^2$, and under periodic-plus-tilt boundary conditions $u(x + L e_j) = u(x) + L w e_j$ equals $\frac{\kappa}{2} \|w\|_F^2 L^d$ exactly).

In particular, the effective large-scale elastic modulus $\kappa_{\mathrm{eff}} := \lim_{L \to \infty} L^{-d} \nabla_w^2 \mathbb{E}[F_{\Lambda_L, \beta, V}^{\eta_w}]\big|_{w=0} = \kappa$ receives zero renormalization from the quenched disorder at every temperature $\beta > 0$.

*Proof idea.* Perform the unit-Jacobian change of variables $u(x) = \tilde{u}(x) + w x$ in the partition function $Z_{\Lambda, \beta, V}^{\eta_w}$. Because $w x$ is discrete-harmonic on $\Lambda$ ($\sum_{y \sim x} (w y - w x) = 0$ for every interior site $x \in \Lambda$ and $\tilde{u} = 0$ on $\partial \Lambda$), the cross term $\kappa \sum_{\{x, y\} \in E(\Lambda)} \langle \tilde{u}(x) - \tilde{u}(y), w(x - y)\rangle$ vanishes identically by discrete summation by parts, leaving

$$
\mathcal{H}_{\Lambda, V}^{\eta_w}(\tilde{u} + w \cdot) = \frac{\kappa}{2} \sum_{j = 1}^{d} \|w e_j\|_2^2\, n_j(\Lambda) + \mathcal{H}_{\Lambda, \widetilde{V}}^{0}(\tilde{u}) + \sum_{x \in \Lambda} C_{w\cdot}(x; V),
$$

with $\widetilde{V} \stackrel{d}{=} V$ and $\mathbb{E}[C_{w\cdot}(x; V)] = 0$ for each $x \in \Lambda$. Taking expectations yields the identity.

## Depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): finite-volume elastic Hamiltonian $\mathcal{H}_{\Lambda, V}^\eta$ and free energy $F_{\Lambda, \beta, V}^\eta$
- [Random-bond and random-field disorder correlators](random-bond-and-random-field-correlators.md): statistical shift invariance (modulo additive constants) of the disorder potential $V(x, u)$

## Proof depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): quadratic expansion of the discrete harmonic energy
- [Random-bond and random-field disorder correlators](random-bond-and-random-field-correlators.md): invariance of the disorder law under $u \mapsto u + w x$ modulo zero-mean constants

## Sources

- U. Schulz, J. Villain, E. Brézin, and H. Orland, "Thermal fluctuations in some random field models", *Journal of Statistical Physics* 51 (1988), 1–27, §2, [doi:10.1007/BF01015318](https://doi.org/10.1007/BF01015318).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §2.5, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
