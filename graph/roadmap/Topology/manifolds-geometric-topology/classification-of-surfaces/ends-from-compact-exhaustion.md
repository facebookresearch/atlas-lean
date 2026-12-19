# Computing the end space from a compact exhaustion

**Lemma (Paulin, §4.5, p. 134, immediately after Proposition 4.24).** Let $X$ be a locally compact Hausdorff space, and let $(K_n)_{n\ge 1}$ be a sequence of compact subsets whose union is $X$, with $K_n\subseteq\operatorname{int}_X(K_{n+1})$ for every $n\ge 1$. For a compact subset $K$ of $X$, let $C(K)$ be the discrete set of connected components of $X\setminus K$ whose closures in $X$ are not compact. For $K\subseteq L$, the bonding map from $C(L)$ to $C(K)$ sends a component to the component containing it.

The end space of $X$ is the space of compatible choices in the sets $C(K)$ over all compact subsets $K$, with the subspace topology from their product (Paulin, §4.5, p. 133). Restriction to the coordinates $K_n$ is a homeomorphism from this end space onto the space of sequences $(U_n)_{n\ge 1}$ with $U_n\in C(K_n)$ and $U_{n+1}\subseteq U_n$, with the subspace topology from the product of the $C(K_n)$.

The interiors of the $K_n$ cover $X$, so every compact subset of $X$ lies in some $K_n$. Thus the sequence of compact sets is cofinal among all compact subsets. In the sequence description, a neighbourhood basis at an end is given by fixing its choices through a finite stage (Paulin, §4.5, p. 134).

## Depends on

- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Product topology](../../topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md)

## Sources

- Frédéric Paulin, [*Topologie, analyse et calcul différentiel*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=133), ENS, 2008–2009, §4.5, p. 133, “L’espace des bouts d’un espace localement compact,” for the inverse-limit definition, and [p. 134](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=134), the paragraph immediately following Proposition 4.24, for the restriction homeomorphism and its neighbourhood basis.
