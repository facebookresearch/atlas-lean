# Continuous cochains on Z_p with inverse limit coefficients

Let $p$ be prime. Let $G$ be a topological group isomorphic to the additive group $\mathbb Z_p$, written multiplicatively with topological generator $\gamma$. Write $D=\langle\gamma\rangle$ for the infinite cyclic subgroup, given the discrete topology. Let $N$ be an abelian topological group with a continuous left $G$-action by automorphisms. Assume that $N$ is isomorphic as a topological $G$-module to an inverse limit $\varprojlim_{k\ge1} N_k$ of discrete continuous $G$-modules, where $p^k N_k=0$.

Restriction from continuous cochains on $G$ to ordinary cochains on $D$ is a quasi-isomorphism, that is, it induces isomorphisms in all degrees $n\ge0$:

$$
H^n_{\mathrm{cont}}(G,N)\xrightarrow{\ \sim\ } H^n(D,N).
$$

The continuous cohomology is therefore computed by $N\xrightarrow{\gamma-1}N$ in degrees $0$ and $1$, where $(\gamma-1)x=\gamma x-x$.

## Depends on

- [The ring of p-adic integers](../../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)
- [Continuous cohomology](continuous-cohomology.md)
- [Cohomology of a profinite group with discrete coefficients](../discrete-coefficients/cohomology-with-discrete-coefficients.md)

## Proof depends on

- [The two-term resolution for an infinite cyclic group](two-term-resolution-for-an-infinite-cyclic-group.md), for the ordinary cochain calculation
- [The first derived limit of a tower](first-derived-limit-of-a-tower.md), for the inverse limit obstruction
- [The difference map of a tower with surjective transition maps is surjective](difference-map-surjective.md), for towers with surjective maps
- [Cohomology of torsion-free procyclic groups](../discrete-coefficients/cohomology-of-torsion-free-procyclic-groups.md), for the discrete levels only

## Expansion

- Replace each level by the image of $N$ and compare both cochain complexes with the derived inverse limits of the corresponding complexes at these levels.
- For coefficients killed by a power of $p$, compare the resolution over the completed group ring with the ordinary cyclic resolution. Check that the resulting comparison is restriction, including evaluation at the chosen generator in degree one.

## Sources

- B. Bhatt, M. Morrow and P. Scholze, [*Integral p-adic Hodge theory*](https://www.numdam.org/item/PMIHES_2018__128__219_0.pdf#page=80), Publications Mathématiques de l’IHÉS 128 (2018), §7, Definition 7.1 and Lemma 7.3(ii) with its proof, pp. 298–299, with one generator, for restriction and the two-term complex. The hypothesis on $N_k$ is annihilation by $p^k$, not finiteness.
