# The 1-2-3 Theorem

Let $N$, $\Gamma$ and $Q$ be [groups](../../../group-basics/group.md), and let

$$
1 \longrightarrow N \longrightarrow \Gamma \xrightarrow{p} Q \longrightarrow 1
$$

be a [short exact sequence](../../../../Algebra/modules/exact-sequence-groups.md). Consider the fibre product, the [subgroup](../../../group-basics/subgroup.md) of the [direct product](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md) $\Gamma \times \Gamma$ given by

$$
P := \{(\gamma_1,\gamma_2) \in \Gamma \times \Gamma : p(\gamma_1)=p(\gamma_2)\}.
$$

If $N$ is [finitely generated](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md), $\Gamma$ is [finitely presented](../../finite-generation-and-presentation/finitely-presented-group.md) and $Q$ is of type $F_3$, then $P$ is finitely presented.

For a natural number $n$, a group $G$ is of type $F_n$ if it has an [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md) $K(G,1)$ with only finitely many $k$-cells for $k \le n$, for some [CW structure](../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md).

## Depends on

- [Group](../../../group-basics/group.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [CW complexes](../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)

## Proof depends on

None.

## Expansion

- Define identity sequences over a group presentation (Baumslag–Bridson–Miller–Short, §1.2, p. 460).
- Define Peiffer equivalence of identity sequences (Baumslag–Bridson–Miller–Short, §1.2, p. 460).
- Define the standard $2$-complex of a group presentation (used without definition in Baumslag–Bridson–Miller–Short, §1.2, p. 460).
- Define the second homotopy module $\pi_2$ of a $2$-complex as a module over its fundamental group (used without definition in Baumslag–Bridson–Miller–Short, §1.2, p. 460).
- Prove that for a presentation $\mathcal P$ of a group $G$, the equivalence classes of identity sequences over $\mathcal P$ under Peiffer moves form a $G$-module naturally isomorphic to the second homotopy module $\pi_2\mathcal P$ of the standard $2$-complex of $\mathcal P$ (stated without proof in Baumslag–Bridson–Miller–Short, §1.2, pp. 460–461, citing Lyndon–Schupp, Chiswell–Collins–Huebschmann and Baik–Harlander–Pride).

## Sources

- Gilbert Baumslag, Martin R. Bridson, Charles F. Miller III and Hamish Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477, https://doi.org/10.1007/s000140050136, read in the open-access publisher copy at https://ems.press/content/serial-article-files/42872: Introduction, the 1-2-3 Theorem and the type $F_n$ convention, p. 459; Sections 1 and 2, pp. 460–465, especially Section 1.1, Theorem 1.2, Lemma 2.1 and Theorem 2.2.
