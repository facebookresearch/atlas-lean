# Matching test functions for general linear inner forms

Let $F$ be a nonarchimedean local field of characteristic zero, let $m,d\geq 1$ be integers, and let $D$ be a central division algebra of dimension $d^2$ over $F$. Set $G=\mathrm{GL}_{md}(F)$ and $H=\mathrm{GL}_m(D)$, with the matching relation on their regular semisimple elements. Take the Haar measures on $G$ and $H$ for which the standard maximal compact subgroups $\mathrm{GL}_{md}(\mathcal O_F)$ and $\mathrm{GL}_m(\mathcal O_D)$, over the rings of integers of $F$ and $D$, have volume one. Fix Haar measures on the centralizers of the regular semisimple elements of $G$ and $H$, transporting the measures under conjugation. For a matching pair $(g,h)$ with common characteristic polynomial $P$, use the same centralizer measure under the identifications of both centralizers with $(F[X]/(P))^\times$ by evaluation at $g$ and $h$. For $J=G$ or $H$, let $J_x$ be the centralizer of $x\in J$, and, for a locally constant compactly supported function $\varphi:J\to\mathbb C$, define its orbital integral at a regular semisimple element $x$ by

$$
O_x^J(\varphi)=\int_{J_x\backslash J}\varphi(y^{-1}xy)\,d\dot y,
$$

where $d\dot y$ is the quotient measure. Let $f:G\to\mathbb C$ and $f':H\to\mathbb C$ be locally constant and compactly supported. If $d=1$, then $D=F$ and $H=G$, and $f$ and $f'$ match if $f=f'$. If $d>1$, they match if both supports lie in the respective regular semisimple loci, $O_g^G(f)=O_h^H(f')$ for every matching pair $(g,h)$, and $O_g^G(f)=0$ for each regular semisimple $g\in G$ that matches no element of $H$.

## Depends on

- [Matching regular semisimple elements of general linear inner forms](regular-semisimple-inner-form-matching.md)

## Proof depends on

None.

## Sources

- A. I. Badulescu, "Global Jacquet–Langlands correspondence, multiplicity one and classification of automorphic representations", Invent. Math. 172 (2008), 383–438, doi:10.1007/s00222-007-0104-8; arXiv:0704.2920v1, §4.6, p. 26.
