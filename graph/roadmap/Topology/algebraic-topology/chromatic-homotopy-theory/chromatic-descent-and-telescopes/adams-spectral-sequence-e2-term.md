# The $E_2$-term of the Adams spectral sequence

Fix a [spectrum](../../stable-homotopy-theory/spectra.md) $E$ satisfying (a) $E$ is a commutative associative [ring spectrum](../../stable-homotopy-theory/ring-spectra.md); (b) $E$ is connective, i.e. the [homotopy groups](../../stable-homotopy-theory/stable-homotopy-groups.md) satisfy $\pi_r(E)=0$ for $r<0$; (c) the map $\mu_*\colon\pi_0(E)\otimes\pi_0(E)\to\pi_0(E)$ induced by the multiplication $\mu\colon E\wedge E\to E$ on the [smash product](../../stable-homotopy-theory/smash-product-of-spectra.md) is an isomorphism; (d) $E$ is flat, i.e. the [generalized homology](../../stable-homotopy-theory/generalized-homology.md) $E_*(E)$ is flat as a left module over $\pi_*(E)$; (e) letting $\theta\colon\mathbb Z\to\pi_0(E)$ be the unique ring homomorphism and $R\subset\mathbb Q$ the largest subring to which $\theta$ extends, $H_r(E;R)$ is finitely generated over $R$ for all integers $r$. Let $X$ be a spectrum with an [$E_*$-Adams resolution](e-star-adams-resolution.md). Then there is a natural spectral sequence $E_{***}(X)$ with [differentials](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md) $d_r\colon E_r^{s,t}\to E_r^{s+r,t+r-1}$ for all $r\ge 2$, $s\ge 0$ and all $t$, such that $E_2^{s,t}=\operatorname{Ext}^{s,t}_{E_*(E)}(E_*(S^0),E_*(X))$.

## Depends on

- [Stable homotopy groups](../../stable-homotopy-theory/stable-homotopy-groups.md)
- [$E_*$-Adams resolution](e-star-adams-resolution.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)
- [The category of spectra](../../stable-homotopy-theory/spectra.md)
- [Ring spectra](../../stable-homotopy-theory/ring-spectra.md)
- [The smash product of spectra](../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Generalized homology represented by a spectrum](../../stable-homotopy-theory/generalized-homology.md)
## Proof depends on

- [$E_*$-Adams resolution](e-star-adams-resolution.md)

## Expansion

- Define comodules over a Hopf algebroid (Ravenel, Appendix 1, Definition A1.1.2).
- Prove that if $E$ satisfies (a)–(e), then $(\pi_*(E), E_*(E))$ is a Hopf algebroid and $E_*(X)$ is a left $E_*(E)$-comodule for every spectrum $X$ (Ravenel, Section 2.2, Proposition 2.2.8).
- Define $\operatorname{Ext}$ of comodules over a Hopf algebroid (Ravenel, Appendix 1, Definition A1.2.3).
- Prove that the diagram of an $E_*$-Adams resolution yields an exact couple and hence a spectral sequence with $d_r\colon E_r^{s,t}\to E_r^{s+r,t+r-1}$ (Ravenel, Section 2.1, 2.1.6–2.1.8).
- Prove that the cohomology of $\operatorname{Ext}^0(E_*(K_0))\to\operatorname{Ext}^0(E_*(\Sigma K_1))\to\cdots$ is $\operatorname{Ext}(E_*(X))$ (Ravenel, Appendix 1, A1.2.4).

## Sources

- Douglas C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://doi.org/10.1090/chel/347), 2nd ed., §2.2, Theorem 2.2.3(a) and Assumption 2.2.5.
