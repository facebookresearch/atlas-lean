# Lieb's $N < 2Z+K$ excess-charge bound for atoms and molecules

If $N$ electrons bound to $K$ clamped nuclei of total charge $Z$ have a ground state, then $N < 2Z+K$. For an atom $N < 2Z+1$; hydrogen binds at most two electrons. The bound holds for fermions, for bosons and without any symmetry condition.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$ (the result does not depend on the kinetic coefficient). Fix $K\ge1$ nuclei with charges $Z_k > 0$ (real) at distinct positions $R_k$, $Z=\sum_kZ_k$, and $q\ge1$ spin states. Let $H_N$ be the clamped-nuclei electronic Hamiltonian, self-adjoint on $H^2$, acting either on $L^2((\mathbb R^3\times\{1,\dots,q\})^N)$ or on its antisymmetric subspace (fermions) or its symmetric subspace (bosons), the same choice being made for every number of electrons, and let $E_N=\inf\operatorname{spec}H_N$ on that space. This operator generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges, two spin states and antisymmetric wavefunctions, to real charges $Z_k>0$, $q$ spin states and these three choices of symmetry; adding the constant nuclear repulsion does not change the statement.

Theorem. If $E_N$ is an eigenvalue of $H_N$, then

$$N < 2Z+K.$$

In particular, if $N\ge2Z+K$ then $E_N=E_{N-1}$ and the $N$-electron system has no ground state.

## Context

Graduate/research. This gives the first bound on the maximal number of electrons that is linear in $Z$ with the factor $2$, and it does not use the Pauli principle. For atoms with fermionic electrons the conjectured truth is $N\le Z+1$, the [sharp ionization conjecture](../sharp-ionization-conjecture.md), or at least $N\le Z+C$ for a universal constant $C$ (Nam, Conjecture 2). The atomic bound $N_c(Z) < 2Z+1$ is part of Theorem 4 of Nam's survey, which credits it to Lieb's paper; the [Ruskai–Sigal finiteness theorem](ruskai-sigal-finiteness-of-negative-ions.md) is the earlier qualitative statement.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)
- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)

## Expansion

Atomic case ($K=1$, nucleus at $0$). Let $H_N\psi=E_N\psi$ and write $H_N=H_{N-1}+h_N+\sum_{j < N}|x_N-x_j|^{-1}$ with $h_N=-\frac12\Delta_N-Z/|x_N|$ and $H_{N-1}$ acting on the other variables. Take the inner product of the equation with $|x_N|\psi$. Since $|x_N|$ commutes with $H_{N-1}$ and $H_{N-1}\ge E_{N-1}\ge E_N$ (the second inequality as in the HVZ theorem, in the same symmetry class), $\langle|x_N|\psi,(H_{N-1}-E_N)\psi\rangle\ge0$; the kinetic term satisfies $\operatorname{Re}\langle|x|f,-\Delta f\rangle > 0$ for $f\ne0$; and the nuclear term equals $-Z\|\psi\|^2$. Hence $Z > \sum_{j < N}\langle\psi,|x_N||x_N-x_j|^{-1}\psi\rangle$ for $\|\psi\|=1$. Averaging over which electron plays the role of $x_N$ and using $(|x_i|+|x_j|)/|x_i-x_j|\ge1$ gives $NZ > N(N-1)/2$, that is $N < 2Z+1$. For molecules, Lieb runs the same argument with a weight adapted to all $K$ nuclei in place of $|x_N|$, which produces the additional $K$. Missing prerequisites: the inequality $\operatorname{Re}\langle|x|f,-\Delta f\rangle > 0$ on a suitable form domain, and the fact that $|x_N|\psi$ lies in the form domain for an eigenfunction $\psi$.

## Sources

- Elliott H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Physical Review A 29 (1984), no. 6, 3018–3028. <https://doi.org/10.1103/physreva.29.3018>
- Phan Thành Nam, *The ionization problem*, EMS Newsletter 118 (December 2020), 22–27, §2, Theorem 4 and the sketch of Lieb's proof after it, and Conjecture 2. <https://doi.org/10.4171/news/118/6>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009, Chapter 12 (The Ionization Problem, and the Dependence of the Energy on $N$ and $M$ Separately, pp. 221–232). <https://doi.org/10.1017/cbo9780511819681>
