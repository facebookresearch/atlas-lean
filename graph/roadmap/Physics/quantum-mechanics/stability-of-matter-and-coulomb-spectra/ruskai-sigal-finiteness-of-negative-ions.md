# Ruskai–Sigal finiteness theorem for negative molecular ions

For fixed nuclei, only finitely many electrons can be bound: there is $N_c < \infty$ such that for every $N\ge N_c$ the clamped-nuclei Hamiltonian of $N$ electrons has no eigenvalue below its essential spectrum, so $E_N=E_{N-1}$.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$. Fix $q\ge1$ spin states and $K\ge1$ nuclei with charges $Z_k > 0$ at distinct positions $R_k$. For $M\ge1$ let $H_M$ be the clamped-nuclei electronic Hamiltonian (nuclear repulsion included) on $H^2\cap L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^M)$, $E_M=\inf\operatorname{spec}H_M$, and $E_0$ the nuclear repulsion. This operator generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to real charges $Z_k>0$ and $q$ spin states, with the nuclear repulsion added as that page allows. By the HVZ theorem, stated on its page for spinless electrons, together with Lewin's remark there that a similar result holds for particles with internal degrees of freedom such as spin, $\inf\sigma_{\mathrm{ess}}(H_M)=E_{M-1}$ and $E_M\le E_{M-1}$.

Theorem. There is an integer $N_c=N_c(Z_1,\dots,Z_K,R_1,\dots,R_K) < \infty$ such that for all $N\ge N_c$,

$$\operatorname{spec}(H_N)\cap(-\infty,E_{N-1})=\varnothing,\qquad\text{equivalently}\qquad E_N=E_{N-1}.$$

Together with $E_N\le E_{N-1}$ (HVZ), the sequence $E_N$ is nonincreasing and, by the theorem, eventually constant.

## Context

Graduate/research. Ruskai and Sigal proved independently, by different geometric localization methods, that a single nucleus binds only finitely many electrons (Nam, §2). Their papers treat atoms, one nucleus of charge $Z$. Ruskai's first paper proves it when no permutational symmetry is imposed (Theorem 1) and, through the uniqueness and positivity of the ground state, for bosons, with $N_0\le cZ^2$ (p. 458); it remarks that Theorem 1 extends to molecules (p. 458 and §III). Her second paper extends the result to fermions with $N_0\le cZ^{6/5}$ (p. 325), using Sigal's symmetric partition of unity (Lemma 4½, p. 326). Sigal's paper proves that there are no very negative ions for fermionic electrons in the atomic case. The molecular fermionic statement as written rests on Lieb's [excess-charge bound](lieb-excess-charge-bound-for-molecules.md) $N < 2Z_{\mathrm{tot}}+K$ for the existence of a ground state, which gives the explicit choice $N_c=\lceil2Z_{\mathrm{tot}}+K\rceil$. The two formulations are equivalent: if no eigenvalue lies below $E_{N-1}$, then $E_N=\inf\operatorname{spec}H_N=\inf\sigma_{\mathrm{ess}}=E_{N-1}$, and conversely. How large $N_c$ must be for an atom is the subject of the [sharp ionization conjecture](../sharp-ionization-conjecture.md).

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)

## Proof depends on

- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)
- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)
- [Lieb's $N < 2Z+K$ excess-charge bound for atoms and molecules](lieb-excess-charge-bound-for-molecules.md)

## Expansion

Localize configuration space with a partition of unity according to which electron is farthest from the nuclei and how far it is relative to the others. In the region where the outermost electron is at distance $r$, the repulsion from the other $N-1$ electrons, which lie mostly inside radius $r$, exceeds the attraction $Z_{\mathrm{tot}}/r$ once $N$ is large compared with $Z_{\mathrm{tot}}$; the IMS localization error is of order $r^{-2}$ and is dominated for large $r$. In the complementary regions, compactness arguments as in the HVZ theorem apply. Together these show $H_N\ge E_{N-1}$ for $N$ large. Alternatively, Lieb's excess-charge bound shows directly that $E_N$ is not an eigenvalue for $N\ge2Z_{\mathrm{tot}}+K$, hence $E_N=E_{N-1}$ there. Missing prerequisites: the IMS localization formula, partitions of unity adapted to the farthest electron, and Persson's characterization of the bottom of the essential spectrum.

## Sources

- Mary Beth Ruskai, *Absence of discrete spectrum in highly negative ions*, Communications in Mathematical Physics 82 (1982), no. 4, 457–469, Theorem 1 and the boson extension (p. 458), §III (molecules). <https://doi.org/10.1007/bf01961235>
- Mary Beth Ruskai, *Absence of discrete spectrum in highly negative ions, II. Extension to fermions*, Communications in Mathematical Physics 85 (1982), no. 2, 325–327, the main result (p. 325) and Lemma 4½ (p. 326). <https://doi.org/10.1007/bf01254463>
- I. M. Sigal, *Geometric methods in the quantum many-body problem. Nonexistence of very negative ions*, Communications in Mathematical Physics 85 (1982), no. 2, 309–324. <https://doi.org/10.1007/bf01254462>
- Elliott H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Physical Review A 29 (1984), no. 6, 3018–3028. <https://doi.org/10.1103/physreva.29.3018>
- Phan Thành Nam, *The ionization problem*, EMS Newsletter 118 (December 2020), 22–27, §2. <https://doi.org/10.4171/news/118/6>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009, Chapter 12 (The Ionization Problem, and the Dependence of the Energy on $N$ and $M$ Separately, pp. 221–232). <https://doi.org/10.1017/cbo9780511819681>
