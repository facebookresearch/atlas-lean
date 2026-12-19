# Hopf–Whitehead injectivity and composition formulas

Let $l>1$ be an integer. For every integer $k$, let $\widehat k:S^l\to S^l$ be an effectively constructible PL map of degree $k$ fixing the wedge point, and use the [Whitehead maps $W_2(a)$ and $W(a)$](whitehead-maps.md), chosen as effectively constructible PL maps of [finite simplicial complexes](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md) on subdivisions. Write $\simeq$ for homotopy.

For $x=(x_1,x_2)\in\mathbb Z^2$, let $\widehat x:S^l_1\vee S^l_2\to S^l$ restrict to $\widehat{x_j}$ on the $j$-th sphere. Let $\lambda,\mu:S^l\to S^l\vee S^l$ be the two inclusions. For $x,y\in\mathbb Z^2$, let $h_{x,y}:S^l_1\vee S^l_2\to S^l\vee S^l$ restrict on the $j$-th sphere to a representative of $\lambda\circ\widehat{x_j}+\mu\circ\widehat{y_j}$, where addition is in $\pi_l(S^l\vee S^l)$.

For every $a,a'\in\mathbb Z$ and every $x,y\in\mathbb Z^2$:

(a1) If $l$ is even and $W(a)\simeq W(a')$, then $a=a'$.

(a2)

$$
\widehat x\circ W_2(a)\simeq W(ax_1x_2).
$$

(b1) If $W_2(a)\simeq W_2(a')$, then $a=a'$.

(b2) If $l$ is odd, then

$$
h_{x,y}\circ W_2(2a)
\simeq W_2\bigl(2a(x_1y_2-x_2y_1)\bigr).
$$

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Whitehead maps and their integer multiples](whitehead-maps.md)

## Proof depends on

- [Effective degree and homotopy classification for sphere maps](sphere-degree-theorem.md)
- [Whitehead maps and their integer multiples](whitehead-maps.md)

## Expansion

- Define the integer linking coefficient $\operatorname{lk}(A,B)$ of disjoint oriented PL cycles $A$ and $B$ occurring as regular-value preimages, as the algebraic intersection number of $A$ with an oriented PL chain whose boundary is $B$ (used without definition in Skopenkov, 2023, Section 2, linking-coefficient paragraph, citing Seifert and Threlfall, A Textbook of Topology, 1980, or Skopenkov, Algebraic Topology From Algorithmic Standpoint, Section 4).
- Prove that $H(\psi)=\operatorname{lk}(\psi^{-1}(y_1),\psi^{-1}(y_2))$ is well-defined for a PL map $\psi:S^{2l-1}\to S^l$ and distinct regular values $y_1,y_2$ (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a1)).
- Prove that the linking-defined Hopf invariant $H$ is invariant under homotopy (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a1)).
- Prove that for even $l$ the Hopf invariant satisfies $H(W(a))=\varepsilon\,2a$ for all integers $a$, where $\varepsilon\in\{-1,1\}$ is fixed by the orientation conventions (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a1)).
- Prove that $H_\vee(\psi)=\operatorname{lk}(\psi^{-1}(y_1),\psi^{-1}(y_2))$ is well-defined for a PL map $\psi:S^{2l-1}\to S^l\vee S^l$ and regular values $y_1,y_2$ in the respective sphere summands (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(b1)).
- Prove that the linking-defined Whitehead invariant $H_\vee$ is invariant under homotopy (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(b1)).
- Prove that the Whitehead invariant satisfies $H_\vee(W_2(a))=\varepsilon a$ for all integers $a$, where $\varepsilon\in\{-1,1\}$ is fixed by the orientation conventions (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(b1)).
- Define $[f,g]:S^{2l-1}=\partial(D^l\times D^l)\to X$ for pointed maps $f,g:S^l\to X$ by gluing $f\circ c\circ\operatorname{pr}_2$ on $S^{l-1}\times D^l$ to $g\circ c\circ\operatorname{pr}_1$ on $D^l\times S^{l-1}$, where $c:D^l\to S^l$ collapses the boundary to the basepoint and $\operatorname{pr}_j$ is the projection onto the $j$-th disk factor (Skopenkov, 2023, Section 2, proof of Theorem 1.6(a2) and (b2)).
- Prove that the boundary-gluing Whitehead product depends only on the pointed homotopy classes of its two arguments (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a2) and (b2)).
- Prove that the boundary-gluing Whitehead product satisfies $F\circ[f,g]=[F\circ f,F\circ g]$ for pointed maps $f,g:S^l\to X$ and $F:X\to Y$ (Skopenkov, 2023, Section 2, proof of Theorem 1.6(a2) and (b2)).
- Prove that the Whitehead product is additive in its first argument, so $[\alpha_1+\alpha_2,\gamma]=[\alpha_1,\gamma]+[\alpha_2,\gamma]$ for $\alpha_1,\alpha_2,\gamma\in\pi_l(X)$ (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a2) and (b2)).
- Prove that the Whitehead product satisfies $[\alpha,\gamma]=(-1)^l[\gamma,\alpha]$ for $\alpha,\gamma\in\pi_l(X)$ (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a2) and (b2)).
- Prove that compositions of degree representatives satisfy $\widehat r\circ\widehat t\simeq\widehat{rt}$ for integers $r,t$ (stated without proof in Skopenkov, 2023, Section 2, proof of Theorem 1.6(a2)).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), read as [arXiv:2008.00492v2](https://arxiv.org/abs/2008.00492v2): Section 1, Theorem 1.6(a1), (a2), (b1), (b2); Section 2, the construction and proof sketches for those parts.
