# Functoriality of Khovanov homology up to sign (Jacobsson and Bar-Natan)

Isotopic smooth link cobordisms in $\mathbb{R}^3 \times [0, 1]$ induce the same morphism on Bar-Natan's formal Khovanov bracket up to homotopy and overall sign, making Khovanov homology a projective functor on smooth link cobordisms.

**Theorem (Jacobsson 2004, Theorem 1; Bar-Natan 2005, Theorem 4; Khovanov 2006).** Let $M_1$ and $M_2$ be two movies between diagrams $D_0$ and $D_1$ representing smoothly isotopic oriented link cobordisms $\Sigma_1 \simeq \Sigma_2 : L_0 \to L_1$ rel boundary in $\mathbb{R}^3 \times [0, 1]$. Then there exists a sign $\varepsilon \in \{+1, -1\}$ such that

$$
\Phi_{M_1} \simeq \varepsilon \, \Phi_{M_2} \quad \text{in } \operatorname{Kom}_{/h}\bigl(\operatorname{Mat}(\mathcal{C}\mathrm{ob}^3_{\bullet/l}(\emptyset))\bigr).
$$

In particular, on Khovanov homology over any commutative ring $R$, every smooth link cobordism $\Sigma : L_0 \to L_1$ induces a homomorphism $\Phi_\Sigma : \operatorname{Kh}^{i,j}(L_0; R) \to \operatorname{Kh}^{i, j + \chi(\Sigma)}(L_1; R)$ that is well-defined up to an overall sign $\pm 1$ and satisfies $\Phi_{\Sigma_2 \circ \Sigma_1} = \pm \Phi_{\Sigma_2} \circ \Phi_{\Sigma_1}$ and $\Phi_{L \times [0,1]} = \pm \mathrm{id}$.

## Depends on

- [Movie-induced cobordism chain maps on the formal bracket and Khovanov homology](cobordism-induced-chain-maps-from-movies.md)
- [Movie representations and the Carter-Saito movie-move theorem](movie-representation-and-carter-saito-movie-moves.md)

## Proof depends on

- [Movie-induced cobordism chain maps on the formal bracket and Khovanov homology](cobordism-induced-chain-maps-from-movies.md)
- [Movie representations and the Carter-Saito movie-move theorem](movie-representation-and-carter-saito-movie-moves.md)
- [Planar-algebra locality and Reidemeister homotopy invariance of the formal bracket](bar-natan-canopolis-and-tangle-invariance.md)
- [Reversible Carter-Saito movie moves on the formal bracket](bar-natan-reversible-movie-moves.md)

## Expansion

The [reversible movie-move check](bar-natan-reversible-movie-moves.md) covers MM1–MM10 in Bar-Natan's integral undotted quotient: MM1–MM5 use inverse Reidemeister equivalences, and MM6–MM10 use Kh-simplicity of their endpoint tangles. The remaining steps are to verify the two local clips in both time directions for each of MM11–MM15 (Bar-Natan, Section 8.3, Figure 13, pp. 1479–1481) and to explain how the movie-move checks pass to the dotted category in the statement.

## Sources

- M. Jacobsson, *An invariant of link cobordisms from Khovanov homology*, Algebr. Geom. Topol. 4 (2004), 1211-1251, Theorem 1, [doi:10.2140/agt.2004.4.1211](https://doi.org/10.2140/agt.2004.4.1211).
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005), 1443-1499, Theorem 4 and Section 8, [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).
- M. Khovanov, *An invariant of tangle cobordisms*, Trans. Amer. Math. Soc. 358 (2006), no. 1, 315-327, Theorem 1, [doi:10.1090/S0002-9947-05-03665-2](https://doi.org/10.1090/S0002-9947-05-03665-2).
