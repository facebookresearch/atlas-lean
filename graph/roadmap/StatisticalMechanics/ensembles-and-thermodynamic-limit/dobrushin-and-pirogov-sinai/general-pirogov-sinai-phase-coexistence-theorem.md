# General Pirogov–Sinai theorem on low-temperature phase coexistence

For a finite-spin lattice model in $d\ge2$ with finitely many periodic ground states satisfying the Peierls contour condition, Pirogov–Sinai theory constructs extremal periodic Gibbs phases and maps the complete low-temperature phase diagram without requiring a global spin symmetry.

Let $d\ge2$ and let $E$ be a finite single-spin space. Let $\Phi^{(0)}$ be a translation-invariant finite-range interaction on $E^{\mathbb Z^d}$ having periodic ground states

$$
\mathcal G_0=\{\omega^{(1)},\ldots,\omega^{(r)}\},
\qquad r\ge2,
$$

of equal specific energy $e_0$, and suppose $\Phi^{(0)}$ satisfies the Peierls condition with constant $\rho>0$. Let

$$
\Phi(\lambda)=\Phi^{(0)}+
 \sum_{a=1}^{r-1}\lambda_a\Phi^{(a)}
$$

be a smooth finite-range $(r-1)$-parameter perturbation, with every $\Phi^{(a)}$ periodic under a common translation sublattice, that removes the ground-state degeneracy linearly: if $e_q(\lambda)$ is the energy density of ground state $q$, then the Jacobian at $\lambda=0$ of

$$
\lambda\longmapsto
 \bigl(e_1(\lambda)-e_r(\lambda),\ldots,
       e_{r-1}(\lambda)-e_r(\lambda)\bigr)
$$

is nonsingular.

**Theorem (Pirogov–Sinai).** There are $\beta_0<\infty$ and a neighborhood $U$ of $0$ such that, for every $\beta\ge\beta_0$:

1. there are metastable free energies $f_1(\beta,\lambda),\ldots,f_r(\beta,\lambda)$, and phase $q$ is stable exactly when

    $$
    f_q(\beta,\lambda)=\min_{1\le m\le r}f_m(\beta,\lambda);
    $$

2. every stable phase $q$ yields an extremal periodic Gibbs measure obtained as the weak limit of finite-volume measures with $\omega^{(q)}$ boundary condition, and this measure is a small perturbation of $\omega^{(q)}$, with local excitation probability $O(e^{-c\beta\rho})$;
3. there is a unique coexistence point $\lambda^*(\beta)\in U$, tending to $0$ as $\beta\to\infty$, where all $r$ phases coexist,

    $$
    f_1(\beta,\lambda^*)=\cdots=f_r(\beta,\lambda^*),
    $$

    together with smooth lower-dimensional coexistence manifolds separating the single-phase regions, homeomorphic to the zero-temperature phase diagram.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): general finite-spin Gibbs specifications and weak limits
- [Peierls condition for finite-range lattice interactions](peierls-condition-for-finite-range-lattice-interactions.md): periodic ground states, the Peierls constant $\rho$, and contour-energy control
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): labelled contours and recursive partition functions
- [External-contour probabilities are bounded by products of contour weights](external-contour-probability-bound.md): contour suppression in a stable phase

## Expansion

Extend the parameter-dependent truncation and metastable-pressure construction from constant reference spins to the general periodic ground-state setting, including existence and parameter control of the truncated pressures. Prove the finite-volume estimates used by the contour comparison, including the inductive upper bound, and deduce recovery of the original contour model in every minimizing phase. Verify the quantitative contraction hypotheses for the target perturbation to establish uniqueness of the full coexistence point and its convergence to zero at low temperature. Relate the resulting phase coordinates to the zero-temperature diagram for all coexistence strata and prove their asserted smoothness; the fixed-point argument alone yields only a homeomorphism. Construct the periodic Gibbs limits for the stable labels, prove the local excitation bound, and establish extremality. The Blume–Capel pages are a worked example, not a proof of these general steps.

## Proof depends on

- [Zahradník’s truncated contour weight](zahradnik-truncated-contour-weight.md)
- [Metastable free energy from the truncated contour pressure](zahradnik-metastable-free-energy.md)
- [A volume comparison for contours changed by truncation](contour-instability-volume-comparison.md)
- [Fixed-point inversion of metastable phase coordinates](metastable-phase-coordinate-inversion.md)

## Sources

- S. A. Pirogov and Ya. G. Sinai, "Phase diagrams of classical lattice systems", *Theoretical and Mathematical Physics* 25 (1975), 1185–1192, [doi:10.1007/BF01040127](https://doi.org/10.1007/BF01040127); Part II, 26 (1976), 39–49, [doi:10.1007/BF01038255](https://doi.org/10.1007/BF01038255).
- M. Zahradník, "An alternate version of Pirogov–Sinai theory", *Communications in Mathematical Physics* 93 (1984), 559–581, [doi:10.1007/BF01212295](https://doi.org/10.1007/BF01212295).
