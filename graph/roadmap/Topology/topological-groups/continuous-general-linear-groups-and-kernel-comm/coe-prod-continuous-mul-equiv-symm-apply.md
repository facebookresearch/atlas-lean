# Coe prod Continuous Mul Equiv symm apply

Let $I$ be a finite index type with decidable equality, and $R$, $S$ semirings, each with an arbitrary topology. Give the matrices $\mathrm{M}_I(R)$ the product (entrywise) topology and the general linear group $\mathrm{GL}_I(R)$ the topology it carries as the group of units of $\mathrm{M}_I(R)$, and likewise for $S$ and for the product semiring $R \times S$. The [continuous product equivalence](prod-continuous-mul-equiv.md) is the group isomorphism $\Phi \colon \mathrm{GL}_I(R \times S) \cong \mathrm{GL}_I(R) \times \mathrm{GL}_I(S)$ sending a matrix to its two coordinate matrices. It is a homeomorphism for these topologies. For $(g_1, g_2) \in \mathrm{GL}_I(R) \times \mathrm{GL}_I(S)$ and indices $i, j \in I$, the $(i, j)$ entry of the matrix $\Phi^{-1}(g_1, g_2)$ is the pair $((g_1)_{ij}, (g_2)_{ij}) \in R \times S$.

## Sources

- [`Matrix.GeneralLinearGroup.coe_prodContinuousMulEquiv_symm_apply`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Algebra/Group/Matrix/GeneralLinearGroup.lean#L114).
