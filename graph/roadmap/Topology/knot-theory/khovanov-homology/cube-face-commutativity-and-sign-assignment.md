# Face commutativity of the resolution cube and sign assignments

Every two-dimensional face of the unsigned cube of resolutions commutes, and multiplying each edge by a standard hypercube sign assignment makes every face anticommute so that the resulting total differential squares to zero.

Let $D$ be a link diagram with ordered crossings $v_1, \dots, v_c$ and commutative ring $R$.

1. **Unsigned face commutativity:** For any state $\alpha \in \{0,1\}^c$ and distinct indices $1 \le r < s \le c$ with $\alpha_r = \alpha_s = 0$, let $\alpha^{(r)}, \alpha^{(s)}$ flip one coordinate and $\alpha^{(r,s)}$ flip both. Then the unsigned edge maps satisfy

$$
d_{\alpha^{(r)} \to \alpha^{(r,s)}} \circ d_{\alpha \to \alpha^{(r)}} = d_{\alpha^{(s)} \to \alpha^{(r,s)}} \circ d_{\alpha \to \alpha^{(s)}}.
$$

Every planar configuration of two local saddles on disjoint disks falls into one of five cases: disjoint-circle operations (functoriality of $\otimes$), two merges (associativity and commutativity of $m$), two splits (coassociativity and cocommutativity of $\Delta$), a merge followed by a split or a split followed by a merge on connected circles (the Frobenius identity $(m \otimes \mathrm{id})(\mathrm{id} \otimes \Delta) = \Delta \circ m$), and the genus-one split-then-merge on a single circle where $m \circ \Delta(1) = 2X$ and $m \circ \Delta(X) = 0$ agrees along both paths.
2. **Anticommutative sign assignment:** Define the standard sign on an edge $\xi : \alpha \to \alpha^{(r)}$ by $\varepsilon(\xi) = (-1)^{\sum_{u < r} \alpha_u}$. Then for every $2$-face, the product of the four edge signs is $-1$, so the signed edge maps $\varepsilon(\xi) d_\xi$ anticommute on every $2$-face. More generally, any two sign assignments on the $1$-skeleton of $[0,1]^c$ with product $-1$ around every $2$-face differ by a $0$-cochain on the vertices (since $H^1([0,1]^c; \mathbb{Z}/2\mathbb{Z}) = 0$) and therefore yield canonically isomorphic cochain complexes.

## Depends on

- [Cube of resolutions and merge/split edge maps](cube-of-resolutions-and-edge-maps.md)

## Proof depends on

- [Khovanov's graded rank-two Frobenius algebra](khovanov-graded-frobenius-algebra.md)
- [Cube of resolutions and merge/split edge maps](cube-of-resolutions-and-edge-maps.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 4.1, Proposition 25, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
