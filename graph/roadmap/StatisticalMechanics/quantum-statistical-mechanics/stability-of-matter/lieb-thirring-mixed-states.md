# Lieb–Thirring bound for mixed fermionic states with spin

There is a universal constant $K>0$ such that for all integers $q,N\ge 1$ and every positive trace-one density matrix $\Gamma$ on $\bigwedge^N L^2(\mathbb R^3;\mathbb C^q)$ of finite kinetic energy,

$$
T_\Gamma\ \ge\ K q^{-2/3}\int_{\mathbb R^3}\rho_\Gamma(r)^{5/3}\,dr.
$$

Here $T_\Gamma$ is the expectation in quadratic-form sense of $\sum_{i=1}^N(-\Delta_{r_i})$, and $\rho_\Gamma$ is the spin-summed spatial number density of mass $N$. The constant is independent of the rank of $\Gamma$ as well as of $N$ and $q$. This includes all normalized antisymmetric $H^1$ wave functions as rank-one states, without assuming a determinant form.

## Depends on

- [Density and kinetic energy of a fermionic ensemble](fermionic-ensemble-density.md).

## Proof depends on

- [Pauli bound on one-particle occupations](pauli-occupation-bound.md): the one-particle operator and its kinetic trace.
- [Lieb–Thirring inequality with fractional occupations](lieb-thirring-with-occupations.md): apply the scalar estimate to the eigenvectors of each diagonal spin block, not to the generally nonorthogonal components of spin-orbitals.
- [Hölder's inequality](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): combining the $q$ spin densities with counting measure.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, [*Universal Functionals in Density Functional Theory*](https://arxiv.org/abs/1912.10424v4), arXiv:1912.10424v4, §§2.1–2.2, (4), (6), (9)–(10), §4.1, (31)–(32) and the identification of the minimum for integer mass, §4.2, Theorems 11–12, (33) and (35). Their minimum over mixed states of prescribed density uses $-\Delta/2$, so in the convention here $K=2c_{\mathrm{LT}}(3)$ is admissible.
