# Berezinskii–Kosterlitz–Thouless phase transition in the 2D XY model

Despite lacking continuous symmetry breaking by the Mermin–Wagner theorem, the 2D XY and Villain models undergo a Berezinskii–Kosterlitz–Thouless transition from exponential correlation decay at high temperature to algebraic (power-law) decay at low temperature.

Consider the infinite-volume zero-field nearest-neighbor 2D XY model (or 2D Villain model) on $\mathbb{Z}^2$ at inverse temperature $\beta > 0$, with free (or periodic) thermodynamic-limit state $\langle \cdot \rangle_\beta$.

**Theorem (Fröhlich–Spencer, 1981; Berezinskii, 1971; Kosterlitz–Thouless, 1973).** There exist constants $0 < \beta_1 < \beta_2 < \infty$ such that:

1. (High-temperature disordered phase with free vortices.) For all $0 < \beta < \beta_1$, there exist $C(\beta) < \infty$ and $m(\beta) > 0$ such that for all $x \in \mathbb{Z}^2$,

$$
0 \le \langle \cos(\theta_0 - \theta_x) \rangle_\beta \le C(\beta)\, e^{-m(\beta) \|x\|_2}.
$$

2. (Low-temperature quasi-long-range ordered phase with bound vortex pairs.) For all $\beta > \beta_2$, there exist $c(\beta) > 0$ and a renormalized inverse temperature $\beta_{\mathrm{eff}}(\beta) > 0$ (with $\beta_{\mathrm{eff}}(\beta) / \beta \to 1$ as $\beta \to \infty$) giving an exponent $\eta(\beta) = (2\pi \beta_{\mathrm{eff}}(\beta))^{-1} > 0$ such that for all $x \in \mathbb{Z}^2$,

$$
\langle \cos(\theta_0 - \theta_x) \rangle_\beta \ge c(\beta)\, (1 + \|x\|_2)^{-\eta(\beta)}.
$$

Together with the McBryan–Spencer upper bound $O((1 + \|x\|_2)^{-(1-\varepsilon)/(2\pi\beta)})$, this proves that the 2D XY model exhibits a genuine phase transition between exponential and power-law decay without spontaneous magnetization.

## Depends on

- [Planar XY and Villain models on Z^2](planar-xy-and-villain-models.md): planar XY and Villain models on $\mathbb{Z}^2$
- [Vortex-charge decomposition and Coulomb-gas duality of the 2D Villain model](vortex-charge-and-coulomb-gas-duality.md): Coulomb-gas vortex representation of the Villain model
- [McBryan–Spencer algebraic decay bound for the 2D XY model](../mermin-wagner-and-continuous-spins/mcbryan-spencer-algebraic-decay-bound.md): McBryan–Spencer power-law upper bound on two-point correlations

## Proof depends on

- [Vortex-charge decomposition and Coulomb-gas duality of the 2D Villain model](vortex-charge-and-coulomb-gas-duality.md): spin-wave and neutral Coulomb-gas factorization
- [McBryan–Spencer algebraic decay bound for the 2D XY model](../mermin-wagner-and-continuous-spins/mcbryan-spencer-algebraic-decay-bound.md): upper bound confirming absence of long-range order

## Expansion

Break the Fröhlich–Spencer proof into: (1) high-temperature cluster expansion (or Dobrushin uniqueness) proving exponential decay for small $\beta$; (2) Ginibre comparison relating the XY spin-spin correlation to a Coulomb-gas charge-pair fractional expectation; (3) multiscale decomposition of neutral charge ensembles into sparse nested neutral multipoles; (4) electrostatic energy-entropy renormalization bounds on dipole activities at large $\beta$, yielding the power-law lower bound and non-vanishing renormalized stiffness.

## Sources

- J. Fröhlich and T. Spencer, "The Kosterlitz–Thouless transition in two-dimensional abelian spin systems and the Coulomb gas", *Communications in Mathematical Physics* 81 (1981), 527–602, Theorem A, [doi:10.1007/BF01208273](https://doi.org/10.1007/BF01208273).
- J. M. Kosterlitz and D. J. Thouless, "Ordering, metastability and phase transitions in two-dimensional systems", *Journal of Physics C: Solid State Physics* 6 (1973), 1181–1203, [doi:10.1088/0022-3719/6/7/010](https://doi.org/10.1088/0022-3719/6/7/010).
- V. L. Berezinskii, "Destruction of long-range order in one-dimensional and two-dimensional systems having a continuous symmetry group I. Classical systems", *Soviet Physics JETP* 32 (1971), 493–500.
