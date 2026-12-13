# Zhislin's theorem on infinitely many bound states of neutral atoms and positive ions

If the number of electrons satisfies $N < Z_{\mathrm{tot}}+1$, where $Z_{\mathrm{tot}}$ is the total nuclear charge, then the clamped-nuclei Hamiltonian has infinitely many eigenvalues below its essential spectrum; in particular neutral atoms, neutral molecules and positive ions have ground states.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$, and treat the electrons as spinless fermions, as in the HVZ theorem. Fix $K\ge1$ nuclei with charges $Z_k > 0$ (not necessarily integers) at distinct positions $R_k$, $Z_{\mathrm{tot}}=\sum_kZ_k$, and let $H_N$ be the clamped-nuclei electronic Hamiltonian (nuclear repulsion included) on $H^2\cap L^2_{\mathrm a}((\mathbb R^3)^N)$, the antisymmetric functions of $x_1,\dots,x_N\in\mathbb R^3$, with $E_M=\inf\operatorname{spec}H_M$ and $E_0$ the nuclear repulsion. This operator is the spinless analogue of the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, with real charges $Z_k>0$ and the nuclear repulsion added as that page allows.

Theorem. If $N\ge1$ and

$$N < Z_{\mathrm{tot}}+1,$$

then $H_N$ has infinitely many eigenvalues, counted with multiplicity, in $(-\infty,E_{N-1})$, where $E_{N-1}=\inf\sigma_{\mathrm{ess}}(H_N)$. In particular $E_N < E_{N-1}$ and $E_N$ is an eigenvalue. For atoms ($K=1$, charge $Z$) the condition reads $N < Z+1$.

## Context

Graduate. The condition says that when one electron is far away, the remaining $N-1$ electrons and the nuclei have net positive charge $Z_{\mathrm{tot}}-N+1 > 0$, whose long-range Coulomb attraction supports infinitely many Rydberg-like states. In the critical case $N=Z_{\mathrm{tot}}+1$ the outer electron sees no net charge and the conclusion can fail: Hill proved that the hydrogen anion $\mathrm H^-$ ($K=1$, $Z=1$, $N=2$) has only one bound state. For atoms and molecules with spinless fermionic electrons, Lewin states the theorem (a ground state and infinitely many excited states as soon as $N < Z_{\mathrm{tot}}+1$) after his HVZ Theorem 2.1, crediting Zhislin and Sigalov. For atoms, the existence of a ground state when $N < Z+1$ is Theorem 1 of Nam's survey, which states it with spin ignored and recalls that the essential spectrum is $[E_{N-1},\infty)$ by the HVZ theorem. As the title of their 1965 paper says, Zhislin and Sigalov studied the spectrum for atoms on the subspaces corresponding to irreducible representations of the permutation group. The question of how many electrons beyond $Z+1$ an atom can bind is the [sharp ionization conjecture](../sharp-ionization-conjecture.md).

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)

## Proof depends on

- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)
- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)

## Expansion

By the min-max principle it suffices to find, for every $n$, an $n$-dimensional subspace of the form domain on which the energy is strictly below $E_{N-1}$. Take $\Phi$ an approximate ground state of $H_{N-1}$ localized in a ball $B_\rho$ (energy within $\delta$ of $E_{N-1}$), and $n$ orthonormal one-electron functions $f_1,\dots,f_n$ supported in a far shell $\{L < |x| < 2^nL\}$, radial, with kinetic energy of order $L^{-2}$. The antisymmetrized product $\mathcal A(\Phi\otimes f)$ has energy at most $E_{N-1}+\delta+\langle f,(-\frac12\Delta-(Z_{\mathrm{tot}}-N+1)/|x|)f\rangle+$ error terms, by Newton's theorem for the averaged charge of $\Phi$ seen from far away. Because the Coulomb term $-(Z_{\mathrm{tot}}-N+1)/L$ beats the kinetic term $L^{-2}$ for large $L$, the energy is strictly below $E_{N-1}$ on the span; choosing $\delta$ after $L$ completes the argument. Missing prerequisites: the min-max principle for self-adjoint operators bounded below, and Newton's theorem.

## Sources

- Grigorii M. Zhislin, *A study of the spectrum of the Schrödinger operator for a system of several particles*, Trudy Moskovskogo Matematicheskogo Obshchestva 9 (1960), 81–120.
- G. M. Zhislin and A. G. Sigalov, *The spectrum of the energy operator for atoms with fixed nuclei on subspaces corresponding to irreducible representations of the group of permutations*, Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya 29 (1965), 835–860.
- Mathieu Lewin, *Geometric methods for nonlinear many-body quantum systems*, Journal of Functional Analysis 260 (2011), no. 12, 3535–3595, §2.2: Example 2.7 and the paragraph on atoms and molecules after Theorem 2.1; numbers from arXiv:1009.2836v3. <https://doi.org/10.1016/j.jfa.2010.11.017>
- Robert Nyden Hill, *Proof that the $\mathrm H^-$ ion has only one bound state*, Physical Review Letters 38 (1977), no. 12, 643–646. <https://doi.org/10.1103/physrevlett.38.643>
- Phan Thành Nam, *The ionization problem*, EMS Newsletter 118 (December 2020), 22–27, §1, Theorem 1. <https://doi.org/10.4171/news/118/6>
