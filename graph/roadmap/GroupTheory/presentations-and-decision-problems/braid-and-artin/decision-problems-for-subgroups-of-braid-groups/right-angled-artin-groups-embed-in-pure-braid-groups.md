# Every right-angled Artin group is a quasi-isometrically embedded subgroup of a pure braid group

Let $\Gamma$ be a finite simple graph with vertex set $V$ and edge set $E$, and let $A_\Gamma$ be its right-angled Artin group, the group with generators $V$ and relations $uv = vu$ for $\{u, v\} \in E$. Then there are $n \ge 1$ and a quasi-isometric group embedding of $A_\Gamma$ into the pure braid group $P_n$ on $n$ strands: an injective homomorphism $f \colon A_\Gamma \to P_n$ and a constant $C > 0$ with

$$\frac{d_{A_\Gamma}(x, y)}{C} - C \le d_{P_n}(f(x), f(y)) \le C\, d_{A_\Gamma}(x, y) + C \qquad (x, y \in A_\Gamma),$$

where $d_{A_\Gamma}$ and $d_{P_n}$ are word metrics for finite generating sets.

The source writes $G(\Gamma)$ for the group in which two vertex generators commute exactly when they are not adjacent, so its $G(\Gamma)$ is $A_{\Gamma'}$ for the complementary graph $\Gamma'$; since every finite simple graph is a complement, the statement is the same in both conventions. It identifies $B_n$ with the mapping class group of the $n$-punctured disk fixing the boundary pointwise and $P_n$ with the kernel of the permutation action on the punctures.

The source deduces this from its Theorem 1, that for each finite graph $\Gamma$ there is a finite tree $T$ such that $G(\Gamma)$ admits a quasi-isometric group embedding into $G(T)$, and from Lemma 13 (Crisp and Wiest), that $G(\Gamma)$ admits a quasi-isometric group embedding into some $P_n$ when $\Gamma$ is planar ("The proof of Corollary 2 part (1) is immediate from Theorem 1 and the above lemma", Section 5.1).

## Depends on

- [Artin group](../artin-groups/artin-group.md), for right-angled Artin groups
- [Pure braid group](../pure-braid-groups/pure-braid-group.md)
- [Quasi-isometric embedding](../../../../Geometry/metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometric-embedding.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

A good expansion has pages for Theorem 1 of the source (the embedding of $G(\Gamma)$ into $G(T)$ for a finite tree $T$, built as a subtree of the universal cover of $\Gamma$, with the bound $|V(T)| \le 2^{2^{(m-1)^2}}$ for $m = |V(\Gamma)|$ from Section 4), and for Lemma 13 (planar graphs, proved in Section 5.1 by pseudo-Anosov mapping classes supported on overlapping disks and the isomorphism $P_{n-1} \cong \operatorname{PMod}(S^1_{0,n-1}) \cong \operatorname{PMod}(S_{0,n}) \times \mathbb{Z}$), with the change of convention between $G(\Gamma)$ and $A_\Gamma$ made explicit.

## Sources

- S. Kim and T. Koberda, "Anti-trees and right-angled Artin subgroups of braid groups", Geometry & Topology 19 (2015), no. 6, 3289–3306, https://doi.org/10.2140/gt.2015.19.3289; arXiv:1312.6465v4 (Corollary 2 part (1), Theorem 1, Lemma 13 and the sentence after its proof in Section 5.1, of arXiv:1312.6465v4).
