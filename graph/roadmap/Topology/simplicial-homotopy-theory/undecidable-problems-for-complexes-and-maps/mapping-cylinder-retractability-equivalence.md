# Extension is equivalent to retractability after attaching a mapping cylinder

Let $g:P\to Q$ be a simplicial map between [finite simplicial complexes](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md), and let $X$ be a finite simplicial complex containing $P$ as a subcomplex. Define the mapping cylinder $\operatorname{Cyl}(g)$ as the [quotient](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md) of $(|P|\times[0,1])\sqcup|Q|$ that identifies each $(p,1)$ with $|g|(p)$, where $|P|$ and $|Q|$ are the geometric realizations and $|g|$ is the induced PL map. Fix an effectively constructible triangulation of $\operatorname{Cyl}(g)$ with specified copies of $P$ and $Q$, represented by $|P|\times\{0\}$ and $|Q|$, as subcomplexes.

The map $g$ extends to a PL map $X\to Q$ if and only if the identity map of $Q$ extends to a PL map

$$
X\cup_P\operatorname{Cyl}(g)\to Q.
$$

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Coinduced topology and the quotient topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [The mapping cylinder deformation retracts onto the target](../../algebraic-topology/homotopy-theory/mapping-cylinder-deformation-retracts-onto-target.md)
- [Cofibrations (homotopy extension property)](../../algebraic-topology/homotopy-theory/cofibration.md)

## Expansion

- Prove that the mapping cylinder of a simplicial map between finite simplicial complexes admits an effectively constructible triangulation with the specified copies of its domain and target as subcomplexes (stated without proof in Skopenkov, 2023, Section 1, construction of the mapping cylinder following the proof of Theorem 1.2).
- Prove that a PL map $P\to Q$ homotopic to the restriction of a PL map $X\to Q$ itself extends to a PL map $X\to Q$ for the polyhedral pair $P\subset X$, by the [homotopy extension property](../../algebraic-topology/homotopy-theory/cofibration.md) (used without proof in Skopenkov, 2023, Section 1, proof of Proposition 1.8(b), citing the Borsuk Homotopy Extension Theorem).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), arXiv:2008.00492v2: Section 1, Proposition 1.8(b), the construction of the mapping cylinder, and the proof of Proposition 1.8(b).
