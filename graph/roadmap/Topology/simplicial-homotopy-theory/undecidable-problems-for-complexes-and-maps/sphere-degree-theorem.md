# Effective degree and homotopy classification for sphere maps

Let $l>1$ be an integer and let $S^l$ be the boundary of the $(l+1)$-simplex. For every simplicial map $\varphi:P\to Q$ between subdivisions of $S^l$ as a [finite simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md), there is an effectively constructible integer $\deg\varphi$, called its degree, with the following properties.

(a) For every integer $k$, including $k=0$, there is an effectively constructible PL map $\widehat{k}:S^l\to S^l$ of degree $k$.

(b) If PL maps $\varphi,\psi:S^l\to S^l$ have equal degree, then they are homotopic.

(c) Let $u,v:S^l\vee S^l\to S^l$ collapse the second and first sphere, respectively. If PL maps $\varphi,\psi:S^l\to S^l\vee S^l$ satisfy

$$
\deg(u\circ\varphi)=\deg(u\circ\psi),
\qquad
\deg(v\circ\varphi)=\deg(v\circ\psi),
$$

then they are homotopic.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)

## Proof depends on

None.

## Expansion

- Define the local orientation sign of $\varphi$ at a preimage $x$ of a regular value as $+1$ if $\varphi$ preserves orientation on the $l$-simplex containing $x$ and $-1$ if it reverses it (used without definition in Skopenkov, 2023, proof of Theorem 1.5, citing Matoušek, Using the Borsuk–Ulam Theorem, 2003, or Skopenkov, Algebraic Topology From Geometric Viewpoint, 2020, Section 8).
- Prove that the signed regular-value count is independent of the chosen regular value (not covered in Skopenkov, 2023, proof of Theorem 1.5).
- Define $\deg\varphi$ by summing the local orientation signs at the preimages of a point outside the images of the $(l-1)$-simplices of $P$ (Skopenkov, 2023, proof of Theorem 1.5).
- Prove that PL self-maps of $S^l$ with equal degree are homotopic (used without proof in Skopenkov, 2023, proof of Theorem 1.5(b), citing Matoušek, Using the Borsuk–Ulam Theorem, 2003, or Skopenkov, Algebraic Topology From Geometric Viewpoint, 2020, Section 8).
- Prove that for $l>1$, PL maps $S^l\to S^l\vee S^l$ with equal degrees after composition with each of the two collapse maps are homotopic (used without proof in Skopenkov, 2023, proof of Theorem 1.5(c), citing the Hilton Theorem).
- Prove that degree induces a homomorphism $\pi_l(S^l)\to\mathbb Z$ (stated without proof in Skopenkov, 2023, proof of Theorem 1.5(a)).
- Define $\widehat k$ to be the constant map for $k=0$, the identity for $k=1$, an equatorial reflection for $k=-1$, and a PL representative of the sum of $|k|$ copies of $\widehat{\operatorname{sgn}k}$ for other integers $k$ (Skopenkov, 2023, proof of Theorem 1.5(a)).
- Prove that $\deg\widehat k=k$ for $k\in\{-1,0,1\}$ (stated without proof in Skopenkov, 2023, proof of Theorem 1.5(a)).
- Prove that for each nonzero integer $k$, the sum of $|k|$ copies of $\widehat{\operatorname{sgn}k}$ admits an effectively constructible PL representative (stated without proof in Skopenkov, 2023, proof of Theorem 1.5(a)).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), read as [arXiv:2008.00492v2](https://arxiv.org/abs/2008.00492v2): Section 1, Theorem 1.5 and its proof.
