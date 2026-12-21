# Besicovitch covering of a bounded set of centers

For each $n\ge1$ there are positive integers $P_n,Q_n$ with the following properties. Let $A\subseteq\mathbb R^n$ be bounded and let $\mathcal F$ be a collection of closed balls of positive radius. Here $C(x,r)=\{y\in\mathbb R^n:|y-x|\le r\}$. For each $x\in A$ assume that $C(x,r)\in\mathcal F$ for some $r>0$.

- There is an at most countable subfamily $\mathcal G\subseteq\mathcal F$ whose union contains $A$. Every point of $\mathbb R^n$ belongs to at most $P_n$ members of $\mathcal G$.
- There are at most $Q_n$ subfamilies of $\mathcal F$ whose combined union contains $A$. Each subfamily is at most countable, and two distinct balls in the same subfamily have empty intersection.

The balls retain their original radii. The set to be covered is $A$, not the union of all the original balls. The disjointness in the second assertion is within each subfamily, not between subfamilies.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [Indexed centers with positive bounded radii](indexed-centers-and-radii.md)
- [Satellite configurations in a metric space](satellite-configurations.md)
- [Packing multiplicity in a normed group](packing-multiplicity.md)
- [Separated sets and the packing multiplicity](separated-sets-and-multiplicity.md): apply this to the singleton at the origin to obtain a positive family count.
- [The satellite parameter of a finite-dimensional space](satellite-parameter.md)
- [The satellite parameter exceeds one](satellite-parameter-exceeds-one.md)
- [Exclusion of large satellite configurations](exclusion-of-large-satellites.md)
- [Disjoint families under satellite exclusion](disjoint-families-under-satellite-exclusion.md)
- Elementary facts on metric balls, diameters, countable sets and pairwise disjoint families: a chosen radius exceeding the diameter of $A$ gives a single-ball cover; open balls lie in the interiors of the closed balls, so each disjoint layer is countable in the separable space; images and countable unions of countable sets are countable; and each point lies in at most one ball of each layer.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=90), Aalto University, 2 April 2026, §4.1, Theorem 4.2(1–2), p. 87, and interpretation, p. 88 (both conclusions and the original radii). The proof on pp. 90–93 uses Lemma 4.5, pp. 89–90, and compares Euclidean volumes. The dependencies above give the alternative satellite-configuration approach.
