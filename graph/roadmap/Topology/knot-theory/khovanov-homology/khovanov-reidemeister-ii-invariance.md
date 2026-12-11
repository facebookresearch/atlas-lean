# Reidemeister II homotopy invariance of the Khovanov complex

A Reidemeister II move on an oriented link diagram induces a bigraded chain-homotopy equivalence of Khovanov cochain complexes over every commutative ring $R$.

Let $D$ be an oriented link diagram and let $D'$ be obtained from $D$ by a single Reidemeister II move creating one positive and one negative crossing (so $n_+(D') = n_+(D) + 1$ and $n_-(D') = n_-(D) + 1$). Resolving the two new crossings decomposes $C(D'; R)$ as the totalization of a $2 \times 2$ square of complexes corresponding to the four local smoothings $(0,0), (1,0), (0,1), (1,1)$, where the $(0,1)$-smoothing contains a closed inner loop $O$ and the $(1,0)$-smoothing is the original diagram $D$:

- The edge $(0,0) \to (0,1)$ is the split map creating $O$, whose $X$-labeled component is an isomorphism onto the $X$-summand of $(0,1)$.
- The edge $(0,1) \to (1,1)$ is the merge map absorbing $O$, whose $1$-labeled component is an isomorphism from the $1$-summand of $(0,1)$ onto $(1,1)$.

Two applications of the Gaussian elimination lemma cancel both contractible summands (leaving zero in degrees $(0,0)$, $(0,1)$, and $(1,1)$) and yield a bigraded strong deformation-retract chain-homotopy equivalence $C(D'; R) \simeq C(D; R)$.

## Depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Reidemeister moves and Reidemeister's theorem](../combinatorial-link-polynomials/reidemeister-moves-and-theorem.md)
- [Homotopy equivalence of homological complexes](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/chain-homotopy-equivalence.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Gaussian elimination lemma for cochain complexes in an additive category](gaussian-elimination-lemma-for-complexes.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 5.2, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.5.2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
