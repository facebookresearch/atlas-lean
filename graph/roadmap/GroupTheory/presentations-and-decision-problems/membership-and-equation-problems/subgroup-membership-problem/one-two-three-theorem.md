# The 1-2-3 Theorem

Let $N$, $\Gamma$ and $Q$ be [groups](../../../group-basics/group.md), and let

$$
1 \longrightarrow N \longrightarrow \Gamma \xrightarrow{p} Q \longrightarrow 1
$$

be a [short exact sequence](../../../../Algebra/modules/exact-sequence-groups.md). Consider the fibre product, the [subgroup](../../../group-basics/subgroup.md) of the [direct product](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md) $\Gamma \times \Gamma$ given by

$$
P := \{(\gamma_1,\gamma_2) \in \Gamma \times \Gamma : p(\gamma_1)=p(\gamma_2)\}.
$$

The fibre product $P$ has a finite presentation provided $Q$ has type $F_3$, $\Gamma$ is [finitely presented](../../finite-generation-and-presentation/finitely-presented-group.md) and $N$ is [finitely generated](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md).

For a natural number $n$, we say that a group $G$ has type $F_n$ when some [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md) $K(G,1)$, with a suitable [CW structure](../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md), has finitely many cells in each dimension $k \le n$.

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

- [Free group](../../../free-groups/free-group.md)
- [Identity sequences of formal relator conjugates](identity-sequences-of-formal-relator-conjugates.md)
- [Peiffer equivalence of identity sequences](peiffer-equivalence-of-identity-sequences.md)

## Expansion

Check the identity sequence and Peiffer move conventions in §1.2, p. 460. Identify the finiteness
statement about identities needed in the construction of a presentation for the fibre product.

## Sources

- Gilbert Baumslag, Martin R. Bridson, Charles F. Miller III and Hamish Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477, https://doi.org/10.1007/s000140050136, read in the open-access publisher copy at https://ems.press/content/serial-article-files/42872: Introduction, the 1-2-3 Theorem and the type $F_n$ convention, p. 459; Sections 1 and 2, pp. 460–465, especially Section 1.1, Theorem 1.2, Lemma 2.1 and Theorem 2.2.
