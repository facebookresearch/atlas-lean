# Langlands factors of standard real parabolic subgroups

Let $G$ be a linear real reductive Lie group. Fix an Iwasawa decomposition $G=NAK$ with $K$ maximal
compact, and let $P_{\min}=MAN$ be the associated minimal parabolic subgroup, where $M=Z_K(A)$.
Write $\mathfrak a$ and $\mathfrak n$ for the Lie algebras of $A$ and $N$. Let $\Pi$ be the simple roots
among the restricted roots of $\mathfrak a$ occurring in $\mathfrak n$.

Consider the parabolic subgroups $P$ containing $P_{\min}$, with their Langlands decompositions
$P=N_P A_P M_P$ relative to these choices. Here $N_P$ denotes the unipotent factor, $A_P$ the split
component and $M_P A_P$ the Levi factor. These parabolics are indexed bijectively by the subsets $F$ of
$\Pi$. For $P=P_F$ the split component is

$$
A_{P_F}=\{a\in A:a^\alpha=1\text{ for every }\alpha\in F\},
$$

where $a^\alpha$ denotes the value at $a$ of the root character. The endpoints are $P_{\varnothing}=P_{\min}$
and $P_\Pi=G$. For each such $P$ one has

$$
M_P A_P=Z_G(A_P),\qquad N=N_P\rtimes(M_P\cap N),
$$

with $N_P$ the normal factor of the semidirect product. The subgroup $K\cap M_P$ is maximal compact in $M_P$.

## Depends on

- [Iwasawa decomposition of real reductive Lie groups](real-iwasawa-decomposition.md), for the restricted root spaces and choice of positive roots
- [Compact model of the minimal parabolic quotient](minimal-parabolic-compact-quotient.md), for $P_{\min}$ and $M$
- [Simple roots and coroots](../../../LinearAlgebra/root-systems/bases-and-simple-roots/simple-roots-and-coroots.md)
- [Centralizer of a subset](../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md)
- [Semidirect product](../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Lie groups and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md)

## Proof depends on

- [Standard parabolic subgroups](../../../GroupTheory/linear-groups/standard-parabolic-k-subgroup.md), for standardness relative to a minimal parabolic in the algebraic setting
- [Levi decompositions](../../../GroupTheory/linear-groups/parabolic-levi-decomposition.md), for the algebraic factors to compare with the Lie group factors
- [Parabolic subgroups and rational Bruhat decomposition](../../../GroupTheory/linear-groups/parabolic-subgroups-and-rational-bruhat-decomposition.md), for the algebraic classification by subsets of the simple relative roots
- [Relative roots and root subgroups](../../../GroupTheory/linear-groups/relative-root-systems-and-root-subgroups.md), for the root groups in the algebraic description of the factors

## Expansion

Give the construction of the three Langlands factors, which Bernstein and Krötz take as given. Relate the
real parabolics and their split components to the algebraic standard parabolics and their Levi subgroups.
Separate the factorization of $N$ and maximal compactness in $M_P$ from the indexing by simple roots.

## Sources

- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J. Math. 199 (2014), 45–111, arXiv:0812.1684v3, §4, pp. 20 and 22 ($G,K,P_{\min}$), §9.3, p. 39, first three paragraphs (Langlands factors, indexing, both endpoints and maximal compact subgroup).
- A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §§5.12–5.14, pp. 99–100 (algebraic standard parabolics and conjugacy, not the real Lie group factorization).
