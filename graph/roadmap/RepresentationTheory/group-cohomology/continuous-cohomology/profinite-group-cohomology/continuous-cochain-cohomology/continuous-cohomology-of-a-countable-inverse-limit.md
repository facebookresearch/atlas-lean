# Continuous cohomology of a countable inverse limit of finite modules

This node is still to be broken down. Let $G$ be a profinite group and $A$ a compact $G$-module with a presentation
$A = \varprojlim_{n \in \mathbb{N}} A_n$ as a countable inverse limit of finite discrete $G$-modules. Then for every
$i \ge 1$ there is a natural exact sequence

$$
0 \longrightarrow \varprojlim\nolimits^1_n H^{i-1}(G, A_n) \longrightarrow H^i_{\mathrm{cts}}(G, A)
\longrightarrow \varprojlim_n H^i(G, A_n) \longrightarrow 0
$$

of [continuous cohomology](continuous-cohomology.md) groups, with $H^j(G, A_n) = H^j_{\mathrm{cts}}(G, A_n)$ for the
discrete modules $A_n$ and $\varprojlim^1$ the [first derived limit](first-derived-limit-of-a-tower.md).

## Expansion

- A verified reference for the natural short exact sequence when the transition maps between the finite modules need not be surjective.

## Depends on

- [Profinite groups](../../../../../Topology/topological-groups/profinite-groups-and-their-finite-quotients/profinite-groups.md)
- [Compact spaces](../../../../../Topology/topological-spaces/compact-space.md)
- [Discrete modules with a continuous group action](../../../../lie-and-topological-representations/discrete-gmodules/continuous-module.md), for the finite levels $A_n$
- [Product topology](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) and [subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md), for the compatible families in $\prod_n A_n$
- [Continuous cohomology](continuous-cohomology.md), for $H^i_{\mathrm{cts}}(G, -)$
- [Cohomology of a profinite group with discrete coefficients](../discrete-coefficients/cohomology-with-discrete-coefficients.md), for $H^j(G,A_n)$
- [The first derived limit of a tower](first-derived-limit-of-a-tower.md), for $\varprojlim^1$
- [Short exact complexes](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/short-exact-complexes/statement.md)

## Proof depends on

- [Exponential law for the ordinary compact-open topology](../../../../../Topology/not-yet-classified/exponential-law/curry-of-t2-space.md), to write homogeneous cochains as continuous equivariant maps on $G^{q+1}$
- [Continuity into a product](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md), to identify cochains with values in $A$ with compatible families of cochains
- [Surjectivity of the cycle projection](../../../../../Topology/topological-modules/homology-quotients-of-topological-module-complex/homology-surjective.md) and [its kernel consists of boundaries](../../../../../Topology/topological-modules/homology-quotients-of-topological-module-complex/homology-eq-zero-iff-exists-boundary.md), to compute the underlying cohomology groups
- [The Mittag-Leffler condition for towers of finite abelian groups](../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler-of-finite.md)
- [Short exact sequences of discrete topological representations](../../of-discrete.md) and [short exact sequences of continuous cochains](../../map-cochains-module-cat-functor-short-ex.md), applied to each composite $A_m\to A_n$ with codomain restricted to its image
- [The Mittag-Leffler condition](../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md), applied in each cochain degree, not assumed on cohomology
- [Surjectivity of the difference map of a Mittag-Leffler tower](../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/difference-map-surjective-of-is-mittag-l.md), on the original cochain tower
- [The kernel of the difference map](mem-ker-difference-map-iff.md), for the inverse limit, and [its cokernel](first-derived-limit-of-a-tower.md), for $\varprojlim^1$
- [Exactness of the six-term segments of the long exact homology sequence](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md), in cochain degrees $i-1$ and $i$
- [Naturality of the connecting morphism](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/functorial-exact-six-term-homology-sequences/nat-trans.md)

## Informally uses

- [Surjectivity on stable images](../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/map-stable-image.md), for a surjective presentation of the same coefficient module

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter II, §7, Theorem (2.7.5) and its
  proof, pp. 141–142, with the preparations on inverse systems, pp. 138–139. The statement, p. 141 (for $i = 0$
  the left-hand term is $0$):

  > (2.7.5) Theorem. Suppose that the compact $G$-module $A$ has a presentation $A = \varprojlim_{n \in \mathbb{N}} A_n$
  > as a countable inverse limit of finite, discrete $G$-modules. Then there exists a natural exact sequence
  > $0 \longrightarrow \varprojlim^1_n H^{i-1}(G, A_n) \longrightarrow H^i_{\mathrm{cts}}(G, A) \longrightarrow \varprojlim_n H^i(G, A_n) \longrightarrow 0.$
