# Lieb–Yau quantum-mechanical derivation of the Chandrasekhar limit

Starting from the many-body Hamiltonian of $N$ gravitating fermions with relativistic kinetic energy, Lieb and Yau proved that in the limit $N\to\infty$ with $\kappa N^{2/3}$ fixed, where $\kappa$ is the dimensionless gravitational coupling, the quantum ground-state energy is asymptotically given by the semiclassical Chandrasekhar functional, and that the system is stable or collapses according to whether $\kappa N^{2/3}$ lies below or above a critical constant $\tau_c$. This makes the Chandrasekhar mass a theorem of quantum mechanics.

Setting: Use units $\hbar=c=1$. Consider particles of mass $m>0$ with $q$ spin states and coupling $\kappa=Gm^2$, which equals $Gm^2/(\hbar c)$ in ordinary units. On the antisymmetric subspace of $\bigotimes^NL^2(\mathbb R^3;\mathbb C^q)$ let

$$
H_N=\sum_{i=1}^N\left(\sqrt{-\Delta_i+m^2}-m\right)-\kappa\sum_{1\le i< j\le N}\frac{1}{|x_i-x_j|},
$$

and let $E^{Q}(N,\kappa)\in[-\infty,0]$ be the infimum of its spectrum. For nonnegative densities $\rho\in L^1(\mathbb R^3)\cap L^{4/3}(\mathbb R^3)$ with $\int\rho=N$ define the Chandrasekhar functional

$$
\mathcal E^{\mathrm{Ch}}(\rho)=\int_{\mathbb R^3}j(\rho(x))\,dx-\frac{\kappa}{2}\iint\frac{\rho(x)\rho(y)}{|x-y|}\,dx\,dy,\qquad j(\rho)=\frac{q}{(2\pi)^3}\int_{|p|\le p_F(\rho)}\left(\sqrt{p^2+m^2}-m\right)dp,
$$

with Fermi momentum $p_F(\rho)=(6\pi^2\rho/q)^{1/3}$, and let $E^{\mathrm{Ch}}(N,\kappa)$ be its infimum. Let $C_*$ be the best constant in $\iint\rho(x)\rho(y)|x-y|^{-1}dx\,dy\le C_*\left(\int\rho\right)^{2/3}\int\rho^{4/3}$ and set

$$
\tau_c=\frac32\left(\frac{6\pi^2}{q}\right)^{1/3}C_*^{-1},
$$

the value of $\kappa N^{2/3}$ at which the ultrarelativistic kinetic energy $\frac34(6\pi^2/q)^{1/3}\int\rho^{4/3}$ exactly balances the gravitational energy.

**Theorem (Lieb–Yau 1987).** Fix $\tau>0$ and put $\kappa=\tau N^{-2/3}$.

1. If $\tau< \tau_c$, then for all sufficiently large $N$ the energy $E^{Q}(N,\tau N^{-2/3})$ is finite and $E^{Q}(N,\tau N^{-2/3})/E^{\mathrm{Ch}}(N,\tau N^{-2/3})\to1$ as $N\to\infty$; moreover the Chandrasekhar functional has a minimizer, unique up to translation.
2. If $\tau>\tau_c$, then $E^{Q}(N,\tau N^{-2/3})=-\infty$ for all sufficiently large $N$.

Consequently the critical particle number is $N_c\sim(\tau_c\hbar c/(Gm^2))^{3/2}$ and the critical mass $mN_c$ scales as $(\hbar c/G)^{3/2}m^{-2}$, which is Chandrasekhar's limiting mass.

## Depends on

- [Chandrasekhar mass](../compact-stars/chandrasekhar-mass.md)
- [Degenerate-star mass–radius relation](../compact-stars/degenerate-star-mass-radius-relation.md)
- [Lane–Emden equation](../stellar-structure/lane-emden-equation.md)

## Proof depends on

- [Lane–Emden equation](../stellar-structure/lane-emden-equation.md)
- [Chandrasekhar mass](../compact-stars/chandrasekhar-mass.md)

## Expansion

1. Define $H_N$ as a quadratic form on antisymmetric spinor-valued functions and the ground-state energy $E^{Q}$.
2. Define the free Fermi-gas kinetic energy density $j$ and the functional $\mathcal E^{\mathrm{Ch}}$; verify $j(\rho)\le\frac34(6\pi^2/q)^{1/3}\rho^{4/3}$.
3. Prove the Hardy–Littlewood–Sobolev-type inequality with optimal constant $C_*$, whose optimizers are the $n=3$ Lane–Emden profiles.
4. Prove existence and uniqueness up to translation of the Chandrasekhar minimizer for $\tau< \tau_c$ through its Euler–Lagrange equation and radial monotonicity.
5. Prove the upper bound $E^{Q}\le E^{\mathrm{Ch}}(1+o(1))$ with coherent-state trial functions.
6. Prove the matching lower bound with a semiclassical kinetic-energy inequality for relativistic fermions and a correlation estimate replacing the two-body attraction by a mean field.
7. Prove $E^{Q}=-\infty$ for $\tau>\tau_c$ with trial states concentrating at small scales.
8. Restore physical units to identify the critical mass with Chandrasekhar's limit.

## Sources

- E. H. Lieb and H.-T. Yau, "The Chandrasekhar theory of stellar collapse as the limit of quantum mechanics," Communications in Mathematical Physics 112 (1987), 147–174. DOI: 10.1007/BF01217684. Main theorems on the limit $N\to\infty$ with $GN^{2/3}$ fixed and uniqueness of the semiclassical solution.
- E. H. Lieb and H.-T. Yau, "A rigorous examination of the Chandrasekhar theory of stellar collapse," The Astrophysical Journal 323 (1987), 140–144. DOI: 10.1086/165813. Summary of the same results for astrophysicists.
