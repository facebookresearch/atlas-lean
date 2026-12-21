# Ind-coherent sheaves with global nilpotent singular support

Let $X$ be a smooth projective connected curve over $\mathbb C$, let $H$ be a connected reductive algebraic group over $\mathbb C$, and put $Y=\mathrm{LocSys}_H(X)$. Assume that $Y$ is a quasi-smooth derived Artin stack. Take as input a scaling-equivariant isomorphism $\iota:\operatorname{Sing}(Y)\simeq\operatorname{Arth}_H(X)$ over $Y_{\mathrm{cl}}$. In the spectral application, $\iota$ is the canonical comparison with triples. Write $N=\iota^{-1}(\mathcal N_H)$.

The dg-category $\operatorname{IndCoh}_N(Y)$ is the full subcategory of $\operatorname{IndCoh}(Y)$ selected by the following condition. Use smooth descent with extraordinary pullback for ind-coherent sheaves on $Y$. On each smooth affine derived chart $U=\operatorname{Spec}B\to Y$, let $F_U$ be the extraordinary pullback of $F$. On $U$ the ind-coherent category is the ind-completion of the category of $B$-modules with bounded, coherent cohomology over $H^0(B)$. Let $I_U$ be the homogeneous vanishing ideal of the inverse image of $N$ under the chart projection $\operatorname{Sing}(U)\to\operatorname{Sing}(Y)$.

Use the canonical graded algebra homomorphism from $\Gamma(\operatorname{Sing}(U),\mathcal O)$ to $\mathrm{HH}^{2\bullet}(B)$ that sends a polynomial of degree $d$ to Hochschild cohomological degree $2d$. It sends degree-zero functions to their multiplication classes and degree-one generators in $\Gamma(U_{\mathrm{cl}},\mathcal H^1(\mathbb T_U))$ to $\mathrm{HH}^2(B)$ by the canonical map from derived derivations to Hochschild cochains. Here $\mathrm{HH}^n(B)$ consists of morphisms $B\to B[n]$ in the derived category of $B$-bimodules over $\mathbb C$, with $[n]$ denoting cohomological shift. A bimodule morphism acts on a coherent module by derived tensor product over $B$, giving a morphism from that module to its shift; extending this operation by filtered colimits gives the action on ind-coherent objects in the homotopy category.

For each homogeneous $f\in I_U$ of degree $d$, require the sequential colimit of $F_U\to F_U[2d]\to F_U[4d]\to\cdots$ in $\operatorname{IndCoh}(U)$ to vanish, with arrows given by the operator associated to $f$ and its shifts. This condition on every chart defines membership in $\operatorname{IndCoh}_N(Y)$.

## Depends on

- [Derived prestack of de Rham local systems](derived-de-rham-local-systems.md)
- [Stack of singularities of a quasi-smooth derived Artin stack](stack-of-singularities.md)
- [Global nilpotent cone for de Rham local systems](de-rham-global-nilpotent-cone.md)
- [Is Derived Artin](../../../AlgebraicGeometry/derived-algebraic-geometry/derived-stacks/derived-artin-stacks-and-open-substacks/derived-artin-atlas-models/is-derived-artin.md)

## Proof depends on

None.

## Sources

- D. Arinkin and D. Gaitsgory, "Singular support of coherent sheaves and the geometric Langlands conjecture", Selecta Math. (N.S.) 21 (2015), doi:10.1007/s00029-014-0167-5, arXiv:1201.6343v4, §3.1, §4.1.2, equation (4.2), and §11.1.5.
- D. Gaitsgory, "Outline of the proof of the geometric Langlands conjecture for GL(2)", Astérisque 370 (2015), arXiv:1302.2506v3, §§0.4.2, 2.8.4, and 3.3.2, and Corollary 3.2.4.
