# Dyson–Lenard stability of fermionic Coulomb matter

Fix a positive integer $q$ and a real charge bound $Z>0$. There is an explicit constant $C(q,Z)>0$ such that for **all** integers $N,K\ge 1$, all pairwise distinct nuclear positions $R_1,\ldots,R_K\in\mathbb R^3$ and all real charges $0<Z_j\le Z$,

$$
E_0(N,K;R)\ \ge\ -C(q,Z)(N+K).
$$

Here $E_0$ is the infimum of the energy form over unit vectors in the antisymmetric $H^1$ form domain of $N$ fermions with $q$ spin states, with the nuclei held fixed at $R=(R_1,\ldots,R_K)$. Antisymmetry exchanges position and spin together. In units $\hbar^2/(2m)=1$ and $e=1$, the form consists of the kinetic term $\sum_{i=1}^N(-\Delta_{r_i})$ and the potential below, where $r_i\in\mathbb R^3$ is the position of fermion $i$, $i,l$ run from $1$ to $N$ and $j,k$ from $1$ to $K$:

$$
\sum_{i<l}\frac{1}{|r_i-r_l|}-\sum_{i,j}\frac{Z_j}{|r_i-R_j|}
+\sum_{j<k}\frac{Z_jZ_k}{|R_j-R_k|}.
$$

This is stability of the second kind. Neither charge neutrality nor a positive lower bound on the nuclear separations is required.

In Hartree units, with kinetic energy $-\frac12\Delta$, the bound holds with $2C(q, Z)$ in place of $C(q, Z)$, because dilating lengths by a factor $2$ turns that Hamiltonian, with nuclei at $R$, into twice $H_{N,K}(2R)$; it also holds for dynamic nuclei of arbitrary masses and statistics, whose kinetic energy is a nonnegative operator.

## Depends on

- [Many-body Coulomb Hamiltonian](many-body-coulomb-hamiltonian.md): the form domain, nuclear repulsion and variational energy.
- [Stability of the first and second kind](stability-of-first-and-second-kind.md): the uniformity of the lower bound.

## Proof depends on

- [Density lower bound for kinetic energy and Coulomb repulsion](coulomb-density-lower-bound.md): use the rank-one state of each normalized trial function, with number density $\rho$ of mass $N$.
- [Absorbing the four-thirds density term](absorb-four-thirds-density-term.md): integrate at $t=\rho(r)$ with $a=Aq^{-2/3}$ and $b=B$ from the density bound. The linear cost is $b^2N/(2a)$.
- [Thomas–Fermi energy functional](thomas-fermi-energy-functional.md): include the nuclear attraction and repulsion with the remaining kinetic coefficient $\gamma=a/2$.
- [Teller's no-binding theorem](teller-no-binding-theorem.md): use the atomic lower bound for this $\gamma$ and $\sum_j Z_j^{7/3}\le K Z^{7/3}$.

## Remarks

The source's claims beyond the statement above. For equal nuclear charges $Z$ and kinetic operator $-\Delta/(2m)$ with $m>0$, Lundholm (Theorem 7.3, pp. 95–96) gives $1.073\,m q^{2/3}(2Z+1)^2$ as a possible coefficient of $N+K$ using a nearest-nucleus estimate. This is a different proof from the Thomas–Fermi comparison above.

## Background

- [Lieb–Yau electrostatic cell inequality](electrostatic-cell-screening-inequality.md): a different electrostatic estimate, stated for equal nuclear charges.
- [Instability of charged bosonic matter](bosonic-coulomb-instability.md): the contrast without fermionic exclusion.

## Sources

- R. L. Frank, [*The Lieb–Thirring inequalities: recent results and open problems*](https://arxiv.org/abs/2007.09326v1), survey, arXiv:2007.09326v1, §2, pp. 7–11, Theorem 7 and Lemma 8. Theorem 7 treats spinless particles. Lemma 8 gives the pointwise potential bound with the maximum of **unequal** charges, including the reduction to equal nonzero charges by affinity in each charge.
- D. Lundholm, [*Methods of modern mathematical physics: Uncertainty and exclusion principles in quantum mechanics*](https://arxiv.org/abs/1805.03063v1), KTH lecture notes, arXiv:1805.03063v1, §5.2, pp. 72–73, Corollary 6.8 and §7, (7.2)–(7.3), Theorem 7.3 and proof, pp. 95–96. The theorem is stated for equal charges. Its proof gives the explicit spin-dependent bound from precisely the nearest-nucleus estimate of Frank's Lemma 8; the mass in these units is $m=1/2$.
- E. H. Lieb, [*The Stability of Matter and Quantum Electrodynamics*](https://arxiv.org/abs/math-ph/0209034v1), arXiv:math-ph/0209034v1, §§2.2, 3 and 3.1, (2), (4)–(8), for the history and the reduction to Thomas–Fermi theory for electrons. The proof dependencies above give the density-functional route, not the nearest-nucleus proof.
