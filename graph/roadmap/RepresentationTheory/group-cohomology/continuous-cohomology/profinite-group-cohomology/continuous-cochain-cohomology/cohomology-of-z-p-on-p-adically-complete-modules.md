# Continuous cohomology of $\mathbb Z_p$ on $p$-adically complete modules in degrees at least two

Let $p$ be a prime number and $\Gamma$ a profinite group isomorphic to $\mathbb Z_p$. For [continuous cohomology](continuous-cohomology.md):

1. Let $M$ be an abelian group that is complete and separated for the $p$-adic topology, $M=\varprojlim_kM/p^kM$, and let $\Gamma$ act on $M$ by automorphisms such that $\Gamma\times M\to M$ is continuous for this topology. Then $H^n_{\mathrm{cts}}(\Gamma,M)=0$ for all $n\ge2$.
2. Let $E$ be a Banach space over $\mathbb Q_p$ whose norm satisfies $\|x+y\|\le\max(\|x\|,\|y\|)$ for all $x,y\in E$, and let $\Gamma$ act on $E$ by $\mathbb Q_p$-linear maps such that $\Gamma\times E\to E$ is continuous. Then $H^n_{\mathrm{cts}}(\Gamma,E)=0$ for all $n\ge2$.

Neither $M$ nor $E$ has to satisfy a finiteness condition.

## Depends on

- [Continuous cohomology](continuous-cohomology.md)
- [The ring of p-adic integers](../../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md)

## Proof depends on

- [Cohomology of torsion-free procyclic groups](../discrete-coefficients/cohomology-of-torsion-free-procyclic-groups.md), for the quotients $M/p^kM$; for these discrete modules continuous cohomology is the [cohomology with discrete coefficients](../discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [The difference map of a tower with surjective transition maps is surjective](difference-map-surjective.md)
- [The first derived limit of a tower](first-derived-limit-of-a-tower.md)
- [`R¹ lim = 0` for a tower with surjective transition maps](subsingleton-lim-one.md)

## Expansion

In assertion 2 the strong triangle inequality is used to find an open and bounded $\mathbb Z_p$-submodule of $E$. A good expansion adds a page for the exact sequence that compares the cohomology of $M$ with the limit and the first derived limit of the cohomology of the $M/p^kM$, without the assumption that these quotients are finite.

## Related topics

- [Continuous cohomology of a countable inverse limit of finite modules](continuous-cohomology-of-a-countable-inverse-limit.md)
- [Rational ℓ-adic cohomology](rational-l-adic-cohomology.md), for finite-dimensional spaces

## Sources

- The statement and its proof are derived here.
