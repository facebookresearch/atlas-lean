# Testing cohomological $p$-dimension on simple modules

Let $G$ be profinite and $p$ prime. For an integer $n\ge 0$, the test for $\operatorname{cd}_p(G)\le n$ is

$$
H^{n+1}(G,S)=0 \qquad\text{for every simple discrete }G\text{-module }S\text{ with }pS=0.
$$

The test is necessary and sufficient. It is equivalent to requiring $H^q(G,A)=0$ for all $q>n$ whenever
$A$ is a discrete $G$-module in which every element has $p$-power order. Here $H^q$ uses continuous
cochains, and a simple module is nonzero and has no nonzero proper $G$-stable subgroup.

## Depends on

- [Cohomological $p$-dimension](../profinite-group-cohomology/cohomological-pdimension.md)
- [Cohomology with discrete coefficients](../profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md)
- [Simple modules](../../../../Algebra/modules/simple-module.md)

## Proof depends on

- [Cohomology and direct limits](../profinite-group-cohomology/discrete-coefficients/cohomology-commutes-with-direct-limits.md),
  for primary components and unions of finite submodules
- [The long exact sequence](../profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md),
  for extensions of finite modules and the change of degree
- [Acyclicity of induced modules](../profinite-group-cohomology/discrete-coefficients/induced-modules-are-acyclic.md),
  for the passage from degree $n+1$ to higher degrees

## Sources

- D. Harari, [*Cohomologie galoisienne et théorie des nombres*](https://www.imo.universite-paris-saclay.fr/~david.harari/enseignement/cogal/poly.pdf),
  Orsay M2, final 2011–2012 lecture notes, §§3.2–3.3, Definitions 3.6 and 3.7, Proposition 3.8, Corollary 3.10
  and item 1 on p. 40, pp. 36–40; §3.4, opening conventions, Definition 3.13 and Theorem 3.14 with proof,
  pp. 41–42.
