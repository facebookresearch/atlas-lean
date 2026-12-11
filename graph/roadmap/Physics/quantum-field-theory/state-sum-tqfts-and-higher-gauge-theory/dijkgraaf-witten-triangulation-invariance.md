# Triangulation and cohomology-class invariance of Dijkgraaf–Witten theory

The three-dimensional Dijkgraaf–Witten state sum is invariant under all 3D Pachner moves and branching-structure changes, depends only on the cohomology class $[\omega] \in H^3(G, U(1))$, and extends to a 3D Atiyah–Segal TQFT whose modular category of line operators is $\mathcal{Z}(\mathrm{Vec}_G^\omega)$.

Let $G$ be a finite group ($|G| \ge 1$), let $\omega \in Z^3(G, U(1))$ be a normalized $3$-cocycle, and let $Z_{\mathrm{DW}}^{G,\omega}(M, \mathcal{T})$ be the [Dijkgraaf–Witten state sum](dijkgraaf-witten-state-sum-tqft.md) on a closed oriented combinatorial $3$-manifold $(M, \mathcal{T})$.

**Theorem (Invariance and TQFT extension of Dijkgraaf–Witten theory).**

1. **Pachner invariance:** Under a 3D [Pachner](pachner-moves-and-pl-triangulation-equivalence.md) $2\text{--}3$ move (replacing two $3$-simplices by three sharing an interior edge), flat colorings correspond bijectively and the $3$-cocycle identity $d\omega = 1$ equates the products of $\omega^{\pm 1}$ weights on the two sides. Under a $1\text{--}4$ move (inserting an interior vertex $v$), each flat boundary coloring admits exactly $|G|$ flat extensions parameterized by the gauge choice on one edge incident to $v$; the $3$-cocycle identity makes all $|G|$ extensions carry the same phase, and the factor $|G|$ cancels the prefactor change $|G|^{-1}$.
2. **Branching and topological invariance:** $Z_{\mathrm{DW}}^{G,\omega}(M, \mathcal{T})$ is independent of both the triangulation $\mathcal{T}$ and the branching structure, defining a homeomorphism invariant $Z_{\mathrm{DW}}^{G,\omega}(M)$ of closed oriented $3$-manifolds.
3. **Cohomology-class invariance:** If $\omega' = \omega \cdot d\beta$ for a normalized $2$-cochain $\beta : G^2 \to U(1)$, then boundary contributions cancel across every interior $2$-simplex of closed $M$, so $Z_{\mathrm{DW}}^{G,\omega'}(M) = Z_{\mathrm{DW}}^{G,\omega}(M)$.
4. **3D TQFT structure:** Extending the state sum to $3$-cobordisms with triangulated boundaries yields a $3$-dimensional oriented [Atiyah–Segal TQFT](atiyah-segal-tqft-axioms.md) whose modular tensor category of line operators (for the extended theory on $S^1$) is equivalent to the [Drinfeld center](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md) $\mathcal{Z}(\mathrm{Vec}_G^\omega)$.

## Depends on

- [Three-dimensional Dijkgraaf–Witten state-sum model](dijkgraaf-witten-state-sum-tqft.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)

## Proof depends on

- [Three-dimensional Dijkgraaf–Witten state-sum model](dijkgraaf-witten-state-sum-tqft.md)
- [Pachner's theorem on bistellar moves and PL manifold equivalence](pachner-moves-and-pl-triangulation-equivalence.md)
- [Atiyah–Segal axioms for topological quantum field theories](atiyah-segal-tqft-axioms.md)
- [Pointed fusion category Vec_G^omega from a 3-cocycle](../module-categories-and-morita-equivalence/pointed-fusion-category-vec-g-omega.md)
- [Drinfeld center and Müger's modularity theorem](../fusion-and-modular-tensor-categories/drinfeld-center-and-muger-modularity-theorem.md)

## Sources

- [R. Dijkgraaf, E. Witten, *Topological gauge theories and group cohomology*, Commun. Math. Phys. 129 (1990), 393–429, Section 6](https://doi.org/10.1007/bf02096988)
- [D. S. Freed, F. Quinn, *Chern–Simons theory with finite gauge group*, Commun. Math. Phys. 156 (1993), 435–472, Section 1 and Theorem 2.13](https://doi.org/10.1007/bf02096860)
- [V. Turaev, A. Virelizier, *Monoidal Categories and Topological Field Theory*, Progress in Mathematics 322, Birkhäuser (2017), Chapter 13](https://doi.org/10.1007/978-3-319-49834-8)
