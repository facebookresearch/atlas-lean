# Avoidance for subfamilies of intersections

Let $R$ be a commutative ring with $1\ne0$ and let $\mathcal S$ be a set of ideals. Suppose **every** subfamily of $\mathcal S$ satisfies avoidance. Form the family

$$\mathcal T=\left\{\bigcap_{K\in\mathcal U}K:\mathcal U\subseteq\mathcal S\right\},$$

where the empty intersection is $R$. Every subfamily of $\mathcal T$ then satisfies avoidance. The families need not be finite, and avoidance of $\mathcal S$ alone is not the hypothesis.

## Depends on

- [Avoidance for a family of ideals](avoidance-property.md)
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md), for all subfamilies of the given set of ideals.
- [Submodule](../../../../Algebra/modules/submodule.md), for intersections in the ideal lattice of the regular module.

## Proof depends on

- [Avoidance for a family of ideals](avoidance-property.md)
- [Power set of a subset of a fixed set](../../../../SetTheory/sets-functions-relations/power-set.md)

## Expansion

If a test ideal is contained in none of the selected intersections, choose from it a witness outside each intersection. For each witness choose a constituent ideal omitting it. Apply avoidance to the subfamily of these chosen ideals: it cannot cover the test ideal, and neither can the smaller intersections. The remaining construction must allow arbitrary, not just finite, index sets.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §2, Theorem 2.5 and its proof, p. 3. Published in *Journal of Algebra* 582 (2021), 88–99.
