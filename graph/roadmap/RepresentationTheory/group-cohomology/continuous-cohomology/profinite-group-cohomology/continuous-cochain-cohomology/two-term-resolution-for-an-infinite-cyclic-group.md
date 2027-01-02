# The two-term resolution for an infinite cyclic group

Let $D$ be an infinite cyclic group with chosen generator $\gamma$, with the discrete topology. Write $S=\mathbb Z[D]$ for its group ring and $\varepsilon:S\to\mathbb Z$ for the sum of the coefficients. With the trivial $D$-action on $\mathbb Z$, the following is a free $S$-resolution:

$$
0\longrightarrow S\xrightarrow{\ \gamma-1\ }S
\xrightarrow{\ \varepsilon\ }\mathbb Z\longrightarrow 0.
$$

For any abelian group $M$ with a left action of $D$ by automorphisms, ordinary group cohomology $H^n(D,M)$ is computed by the cochain complex with $M$ in degrees $0$ and $1$, differential $m\mapsto\gamma m-m$, and zero terms elsewhere.

## Depends on

- [Action of a monoid or a group on a set](../../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Cochain complexes](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Continuous cohomology](continuous-cohomology.md), for cochains with discrete domain

## Proof depends on

- [Homogeneous Cochains Iso](../homogeneous-cochains-iso.md)
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md)

## Sources

- B. Bhatt, M. Morrow and P. Scholze, [*Integral p-adic Hodge theory*](https://www.numdam.org/item/PMIHES_2018__128__219_0.pdf#page=80), Publications Mathématiques de l’IHÉS 128 (2018), §7, Definition 7.1 and Lemma 7.3(i) with its proof, pp. 298–299, with one generator, for the resolution, differential and cohomological degrees.
