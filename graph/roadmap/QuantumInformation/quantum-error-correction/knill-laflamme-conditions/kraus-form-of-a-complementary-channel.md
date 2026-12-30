# Kraus form of a complementary channel

**Lemma.** Let $A$ and $B$ be finite-dimensional complex Hilbert spaces, let $\mathcal N$ be a [quantum channel](../../quantum-operations/quantum-channel.md) from operators on $A$ to operators on $B$, let $V : A \to B \otimes \mathcal E$ be a Stinespring isometry of $\mathcal N$ with finite-dimensional environment $\mathcal E$, so that $\mathcal N(\rho) = \operatorname{Tr}_{\mathcal E}(V \rho V^{*})$, and let $\widehat{\mathcal N}(\rho) = \operatorname{Tr}_B(V \rho V^{*})$ be the [complementary channel](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md) of $\mathcal N$ associated with $V$. For an orthonormal basis $(|i\rangle)$ of $\mathcal E$, let $E_i : A \to B$ be the operators with $V|\varphi\rangle = \sum_i E_i|\varphi\rangle \otimes |i\rangle$ for every $|\varphi\rangle \in A$. Then the $E_i$ are Kraus operators of $\mathcal N$, that is, $\mathcal N(\rho) = \sum_i E_i \rho E_i^{*}$, and

$$
\widehat{\mathcal N}(\rho) = \sum_{i,j} \operatorname{Tr}(E_i \rho E_j^{*})\, |i\rangle\langle j|
$$

for every operator $\rho$ on $A$.

## Depends on

- [Complementary channel and coherent-information representation](../../quantum-shannon-theory/quantum-channel-capacities/coherent-information-and-complementary-channel.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Finite-dimensional Stinespring dilation of a quantum channel](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/finite-dimensional-stinespring-dilation.md)
- [Partial trace over the first factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-left.md)
- [Partial trace over the second factor](../../../LinearAlgebra/linear-maps-and-duality/partial-trace/partial-trace-right.md)
- [Finite-family Kraus linear map](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/kraus/kraus-linear-map.md)

## Proof depends on

None.

## Expansion

A good expansion adds and links a page for the block form $V\rho V^{*}=\sum_{i,j}E_i\rho E_j^{*}\otimes|i\rangle\langle j|$ of $V\rho V^{*}$ for an isometry $V$ written in this way.

## Remarks

The source's claims beyond the statement above. Up to the choice of orthonormal vectors $|i\rangle$ in the environment, every channel complementary to $\mathcal N$ arises in this way (p. 2).

## Sources

- Cédric Bény and Ognyan Oreshkov, "General conditions for approximate quantum error correction and near-optimal recovery channels", *Physical Review Letters* 104, 120501 (2010), doi:[10.1103/PhysRevLett.104.120501](https://doi.org/10.1103/PhysRevLett.104.120501) (not read; unverified); read in arXiv:0907.5391v4, <https://arxiv.org/abs/0907.5391v4>, whose equation numbers and page numbers are used: p. 2, the paragraph on dilations before Theorem 1 and Eq. (1), which the source states without proof.

The proof is derived here.
