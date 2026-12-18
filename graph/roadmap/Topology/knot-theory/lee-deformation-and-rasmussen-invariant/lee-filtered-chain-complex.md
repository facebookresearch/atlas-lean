# Lee's filtered cochain complex and filtered homotopy invariance

Replacing $A$ by $A_{\mathrm{Lee}}$ on the signed cube of resolutions defines Lee's filtered cochain complex $(C_{\mathrm{Lee}}(D), d_{\mathrm{Lee}} = d_{\mathrm{Kh}} + \Phi)$, whose filtered chain-homotopy type is an ambient-isotopy invariant of oriented links.

Let $D$ be an oriented link diagram with $n_+ = n_+(D)$ and $n_- = n_-(D)$. As a $\mathbb{Q}$-vector space with homological grading $i$ and quantum grading $j$, $C_{\mathrm{Lee}}^i(D)$ agrees with $C^i(D; \mathbb{Q})$, equipped with the descending *quantum filtration*

$$
F^p C_{\mathrm{Lee}}^i(D) = \bigoplus_{j \ge p} C^{i,j}(D; \mathbb{Q}) \qquad (p \in \mathbb{Z}).
$$

The *Lee differential* $d_{\mathrm{Lee}} : C_{\mathrm{Lee}}^i(D) \to C_{\mathrm{Lee}}^{i+1}(D)$ uses $m_{\mathrm{Lee}}$ and $\Delta_{\mathrm{Lee}}$ with the same hypercube sign assignment, decomposing as $d_{\mathrm{Lee}} = d_{\mathrm{Kh}} + \Phi$, where $d_{\mathrm{Kh}}$ has bidegree $(+1, 0)$ and Lee's perturbation $\Phi$ has bidegree $(+1, +4)$. Because $A_{\mathrm{Lee}}$ is a commutative Frobenius algebra, $d_{\mathrm{Lee}}^2 = 0$ (equivalently $d_{\mathrm{Kh}}^2 = 0$, $\Phi^2 = 0$, and $d_{\mathrm{Kh}} \Phi + \Phi d_{\mathrm{Kh}} = 0$), and $d_{\mathrm{Lee}}(F^p C_{\mathrm{Lee}}^i(D)) \subseteq F^p C_{\mathrm{Lee}}^{i+1}(D)$.

The cohomology $H_{\mathrm{Lee}}^i(D) = H^i(C_{\mathrm{Lee}}^\bullet(D), d_{\mathrm{Lee}})$ inherits the quotient filtration $F^p H_{\mathrm{Lee}}^i(D) = \operatorname{im}\bigl(H^i(F^p C_{\mathrm{Lee}}(D)) \to H^i(C_{\mathrm{Lee}}(D))\bigr)$. Every Reidemeister move induces a filtered chain-homotopy equivalence preserving the filtration degree identically, so the filtered vector space $H_{\mathrm{Lee}}^i(L)$ is an ambient-isotopy invariant of $L$.

## Depends on

- [Lee's filtered Frobenius algebra deformation](lee-filtered-frobenius-algebra.md)
- [Khovanov bigraded cochain complex and Khovanov homology](../khovanov-homology/khovanov-bigraded-chain-complex.md)
- [Ambient-isotopy invariance of Khovanov homology](../khovanov-homology/khovanov-homology-link-invariance.md)

## Proof depends on

- [Lee's filtered Frobenius algebra deformation](lee-filtered-frobenius-algebra.md)
- [Face commutativity of the resolution cube and sign assignments](../khovanov-homology/cube-face-commutativity-and-sign-assignment.md)
- [Ambient-isotopy invariance of Khovanov homology](../khovanov-homology/khovanov-homology-link-invariance.md)

## Sources

- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 4.2, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.3 and Section 3, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
