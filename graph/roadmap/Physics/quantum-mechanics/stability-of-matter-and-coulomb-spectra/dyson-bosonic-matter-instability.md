# Dyson's $N^{7/5}$ instability of bosonic matter theorem

A neutral system of $N$ positive and $N$ negative charged bosons of equal mass has ground state energy of exact order $-N^{7/5}$: Dyson proved the upper bound $-cN^{7/5}$, and Conlon, Lieb and Yau proved the matching lower bound. Without the Pauli principle, Coulomb matter is not stable of the second kind.

Units and model. Use units $\hbar=e=1$ and take all particles to have mass $1$, so each particle has kinetic energy operator $-\frac12\Delta$. For $N\ge1$ consider $2N$ particles at $x_1,\dots,x_{2N}\in\mathbb R^3$ with charges $e_i=+1$ for $i\le N$ and $e_i=-1$ for $i > N$, and

$$H_N=\sum_{i=1}^{2N}-\tfrac12\Delta_i+\sum_{1\le i < j\le 2N}\frac{e_ie_j}{|x_i-x_j|},$$

all particles mobile and spinless, acting on the bosonic space $L^2_{\mathrm{sym}}(\mathbb R^{3N})\otimes L^2_{\mathrm{sym}}(\mathbb R^{3N})$ of functions symmetric under permutations within each charge species, defined through its quadratic form on $H^1$. Let $E(N)=\inf\operatorname{spec}H_N$.

Theorem. There are constants $0 < c\le C < \infty$ and $N_0\ge1$ such that

$$-C\,N^{7/5}\le E(N)\quad(N\ge1),\qquad E(N)\le -c\,N^{7/5}\quad(N\ge N_0).$$

In particular $E(N)/N\to-\infty$, so no bound of the form $E(N)\ge-C'N$ holds.

## Context

Graduate/research. Dyson's upper bound uses a Bogoliubov-type trial state for a two-component charged Bose gas whose correlation energy scales as $N^{7/5}$; Conlon, Lieb and Yau showed this is the true order. Compare the linear bound for fermionic electrons in the stability of matter theorem.

## Depends on

None.

## Proof depends on

None.

## Expansion

Upper bound: place the particles in a box of side $L$ chosen as a power of $N$, use a trial state combining a product state for the two species with Bogoliubov pair excitations, and compute that the negative correlation energy (the Foldy-type energy of a charged Bose gas) beats the kinetic localization cost; optimizing $L$ yields $-cN^{7/5}$. Lower bound: localize into cubes, bound the Coulomb energy below by a screened interaction in each cube, and estimate the resulting ground state energy of each cube by a Bogoliubov-type lower bound, then sum. Missing prerequisites: bosonic symmetric Fock-space formalism, Bogoliubov trial states and their energy, and an IMS-type localization formula for many-body Schrödinger operators.

## Sources

- Freeman J. Dyson, *Ground-State Energy of a Finite System of Charged Particles*, Journal of Mathematical Physics 8 (1967), no. 8, 1538–1545. <https://doi.org/10.1063/1.1705389>
- Joseph G. Conlon, Elliott H. Lieb and Horng-Tzer Yau, *The $N^{7/5}$ law for charged bosons*, Communications in Mathematical Physics 116 (1988), no. 3, 417–448. <https://doi.org/10.1007/bf01229202>
- Douglas Lundholm, *Methods of modern mathematical physics: Uncertainty and exclusion principles in quantum mechanics*, lecture notes, arXiv:1805.03063v1 (8 May 2018), §7, Theorem 7.9, which states the $K^{7/5}$ law for $K$ mobile charged bosons of unit charge and mass, with the minimum over the split into positive and negative charges. <https://arxiv.org/abs/1805.03063v1>
