# Kato's cusp condition theorem for molecular wavefunctions

At an isolated coalescence, where exactly two particles meet, every eigenfunction of a clamped-nuclei molecular Hamiltonian in Hartree units has spherical averages with slope $-Z_A$ times its value at a nucleus $A$ and, for at least two electrons, slope $+\frac12$ times its value at an electron–electron coalescence.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$, so each electron has kinetic energy $-\frac12\Delta$. Let $H_N$ be the clamped-nuclei electronic Hamiltonian

$$H_N=\sum_{i=1}^N\Big(-\tfrac12\Delta_i-\sum_{k=1}^K\frac{Z_k}{|x_i-R_k|}\Big)+\sum_{1\le i < j\le N}\frac1{|x_i-x_j|}$$

with $Z_k > 0$ and distinct $R_k$, self-adjoint on $H^2$, acting on $L^2((\mathbb R^3\times\{1,\dots,q\})^N)$ or its antisymmetric subspace. This operator generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to real charges $Z_k>0$ and $q$ spin states; adding the constant nuclear repulsion would change neither the eigenfunctions nor the statement. Let $H_N\psi=E\psi$ with $\psi\ne0$ in the domain. Then every spin component of $\psi$ is (after modification on a null set) Lipschitz continuous on $\mathbb R^{3N}$; fix one spin component and still call it $\psi$.

Theorem.

1. (Electron–nucleus.) Fix a nucleus $A$ and points $x_2,\dots,x_N$ such that $x_2,\dots,x_N$ are pairwise distinct and distinct from $R_A$ and from all other $R_k$. Define $\bar\psi(r)=\frac1{4\pi}\int_{S^2}\psi(R_A+r\omega,x_2,\dots,x_N)\,d\omega$. Then $\bar\psi$ is differentiable from the right at $r=0$ and

    $$\bar\psi'(0^+)=-Z_A\,\psi(R_A,x_2,\dots,x_N).$$

2. (Electron–electron.) Fix $X\in\mathbb R^3$ and $x_3,\dots,x_N$ such that $X,x_3,\dots,x_N$ are pairwise distinct and distinct from all $R_k$. Define $\tilde\psi(r)=\frac1{4\pi}\int_{S^2}\psi(X+\frac r2\omega,X-\frac r2\omega,x_3,\dots,x_N)\,d\omega$. Then

    $$\tilde\psi'(0^+)=\tfrac12\,\psi(X,X,x_3,\dots,x_N).$$

The same statements hold for any other electron or electron pair, by relabelling.

## Context

Graduate. The cusps explain why Gaussian basis sets converge slowly near nuclei and motivate explicitly correlated methods. With kinetic energy $-\Delta$ instead of $-\frac12\Delta$, the constants become $-\frac12Z_A$ and $+\frac14$. For a pair of electrons with equal spin in an antisymmetric state, $\psi(X,X,\dots)=0$ and part 2 only says that $\tilde\psi'(0^+)=0$; the value $\frac12$ is informative for singlet-type pairs.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)

## Expansion

Since $\psi\in H^2$, write the eigenvalue equation as $-\frac12\Delta\psi=(E-W)\psi$ with $W$ the Coulomb potential and invert the Laplacian to obtain an integral equation; this yields Lipschitz continuity and real-analyticity away from the coalescence set. Near a configuration where only electron $1$ meets nucleus $A$, the remaining potential is smooth, and averaging the equation over spheres $|x_1-R_A|=r$ gives the radial equation $-\frac12(\bar\psi''+\frac2r\bar\psi')-\frac{Z_A}r\bar\psi=O(1)$, whose solutions bounded at $0$ satisfy $\bar\psi'(0^+)=-Z_A\bar\psi(0)$. For an electron pair, the coordinates $X=\frac12(x_1+x_2)$, $r=x_1-x_2$ give $-\frac12\Delta_1-\frac12\Delta_2=-\frac14\Delta_X-\Delta_r$, and the radial equation $-(\tilde\psi''+\frac2r\tilde\psi')+\frac1r\tilde\psi=O(1)$ yields $\tilde\psi'(0^+)=\frac12\tilde\psi(0)$. Missing prerequisites: elliptic regularity for many-body Schrödinger equations with Coulomb singularities, and spherical averaging of Sobolev functions.

## Sources

- Tosio Kato, *On the eigenfunctions of many-particle systems in quantum mechanics*, Communications on Pure and Applied Mathematics 10 (1957), no. 2, 151–177. <https://doi.org/10.1002/cpa.3160100201>
