# Extension over a mapping cylinder is equivalent to homotopy left divisibility

Let $g:P\to Q$ be a simplicial map between [finite simplicial complexes](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md). Define the mapping cylinder $\operatorname{Cyl}(g)$ as the [quotient](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md) of $(|P|\times[0,1])\sqcup|Q|$ that identifies each $(p,1)$ with $|g|(p)$, where $|P|$ and $|Q|$ are the geometric realizations and $|g|$ is the induced PL map. There is an effectively constructible triangulation of $\operatorname{Cyl}(g)$ with specified subcomplexes isomorphic to $P$ and $Q$, represented by $|P|\times\{0\}$ and $|Q|$, having the following property.

For every finite simplicial complex $Y$ and simplicial map $\beta:P\to Y$, $\beta$ extends to a PL map $\operatorname{Cyl}(g)\to Y$ if and only if there is a PL map $\varkappa:Q\to Y$ such that $\varkappa\circ g$ is homotopic to $\beta$.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Coinduced topology and the quotient topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)

## Proof depends on

- [The mapping cylinder deformation retracts onto the target](../../algebraic-topology/homotopy-theory/mapping-cylinder-deformation-retracts-onto-target.md)
- [Cofibrations (homotopy extension property)](../../algebraic-topology/homotopy-theory/cofibration.md)

## Expansion

- Prove that the mapping cylinder of a simplicial map between finite simplicial complexes admits an effectively constructible triangulation with the specified copies of its domain and target as subcomplexes (stated without proof in Skopenkov, 2023, Section 1, construction of the mapping cylinder following the proof of Theorem 1.2).
- Prove that a PL map $F:\operatorname{Cyl}(g)\to Y$ supplies a homotopy from $F|_P$ to $F|_Q\circ g$ along the cylinder segments (Skopenkov, 2023, Section 1, proof of Proposition 1.8(a)).
- Prove that $(\varkappa\circ r)|_P=\varkappa\circ g$, where $r:\operatorname{Cyl}(g)\to Q$ is the cylinder retraction (Skopenkov, 2023, Section 1, proof of Proposition 1.8(a)).
- Prove that the [homotopy extension property](../../algebraic-topology/homotopy-theory/cofibration.md) of $P\subset\operatorname{Cyl}(g)$ permits the composition of $\varkappa$ with the cylinder retraction to be homotoped to a PL map whose restriction to $P$ is $\beta$ whenever $\varkappa\circ g\simeq\beta$ (not covered in Skopenkov, 2023, Section 1, proof of Proposition 1.8(a)).

## Sources

A. Skopenkov, Extendability of simplicial maps is undecidable, Discrete Comput. Geom. 69, 250–259, 2023, [published version](https://doi.org/10.1007/s00454-022-00454-0), arXiv:2008.00492v2: Section 1, Proposition 1.8(a), the construction of the mapping cylinder, and the proof of Proposition 1.8(a).
