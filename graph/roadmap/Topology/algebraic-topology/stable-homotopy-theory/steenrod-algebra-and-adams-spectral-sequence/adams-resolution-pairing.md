# Pairing of Adams resolutions of the sphere

Let $p$ be a prime, $k=\mathbb F_p$ and $A=\mathcal A_p$ the Steenrod
algebra. Take the canonical mod-$p$ Adams resolution of the sphere spectrum
$\mathbb S$. Write $E_r^{s,t}=E_r^{s,t}(\mathbb S,\mathbb S)$ for its spectral
sequence, with filtration $s$ and internal degree $t$.

For $2\le r\le\infty$, the multiplication of the sphere spectrum
$\mathbb S\wedge\mathbb S\simeq\mathbb S$ induces associative products

$$
E_r^{s,t}\otimes_k E_r^{u,v}\longrightarrow E_r^{s+u,t+v}
\qquad(s,u\ge 0,\ t,v\in\mathbb Z).
$$

For $a\in E_r^{s,t}$ and $b\in E_r^{u,v}$ one has
$ab=(-1)^{(t-s)(v-u)}ba$. For $2\le r<\infty$ the differential satisfies

$$
d_r(ab)=d_r(a)b+(-1)^{t-s}a\,d_r(b),
$$

and the product on $E_{r+1}$ is induced on homology.

Identify $E_2^{s,t}$ with $\operatorname{Ext}^s_A(k,\Sigma^t k)$, where
$\Sigma^t k$ is the trivial module concentrated in degree $t$. For classes
$a$ and $b$ of bidegrees $(s,t)$ and $(u,v)$ on this page, the product is

$$
ab=(-1)^{tu}(a\smile b),
$$

where $\smile$ denotes the cup product in Adams's convention. In Ravenel's
cobar convention the same multiplication on $E_2$ is the external cup
product with $k\otimes_k k$ identified with $k$.

## Depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [The smash product of spectra](../smash-product-of-spectra.md)
- [Sphere spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Exact couple of the mod-p Adams tower](adams-tower-exact-couple.md)
- [The first Adams page as a Hom complex over the Steenrod algebra](adams-first-page-complex.md)
- [Normalization with the terminal Steenrod coaction](normalization-with-the-terminal-steenrod-coaction.md)
- [Degreewise duality of the Steenrod bar and cobar calculations](degreewise-duality-of-the-steenrod-bar-and-cobar-calculations.md)
- [Bilinear composition of Ext classes](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/bilinear-composition-of-ext-classes/statement.md)

## Proof depends on

- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)

## Sources

- J. F. Adams, *On the structure and applications of the Steenrod algebra*, Commentarii Mathematici Helvetici **32** (1958), 180–214, Theorem 2.2(i)–(iii), in particular Theorem 2.2(ii) for the sign on $E_2$.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.3, 2.3.3, in particular 2.3.3(e) and Appendix 1, A1.2.13 for the external cup product.
