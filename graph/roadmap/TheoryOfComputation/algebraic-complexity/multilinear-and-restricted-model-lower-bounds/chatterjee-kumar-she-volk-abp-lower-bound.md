# Chatterjee–Kumar–She–Volk: a quadratic lower bound for algebraic branching programs

Chatterjee, Kumar, She and Volk proved that algebraic branching programs computing an explicit power sum need quadratically many vertices, the first superlinear bound for this model.

**Theorem (Chatterjee–Kumar–She–Volk, 2022).** Let $F$ be a field of characteristic $0$. Every algebraic branching program over $F$ (a layered directed acyclic graph with edges labelled by affine forms, computing the sum over source-to-sink paths of the products of labels) that computes $\sum_{i=1}^{n} x_i^{n}$ has $\Omega(n^2)$ vertices.

## Expansion

Following Kumar's approach, an algebraic branching program with $s$ vertices computing a polynomial of degree $n$ is written as $\sum_{i=1}^{s'} g_i h_i$ plus a low-degree error, where the cut at an intermediate layer gives the decomposition. The authors show that if $\sum x_i^n$ had such a decomposition with $o(n)$ terms at each of many layers, then the variety defined by the factors would contain a large affine subspace on which the power sum is identically structured, contradicting the dimension of the singular locus of $\sum x_i^n$.

Key unstated prerequisites needed before this node is ready for formalization:

- Algebraic branching programs and the layer decomposition $f = \sum g_i h_i + r$.
- Dimension bounds for the singular locus of the power-sum hypersurface.

## Depends on

- [Valiant's VP versus VNP conjecture](../valiant-s-vp-versus-vnp-conjecture.md)

## Proof depends on

- [Valiant's VP versus VNP conjecture](../valiant-s-vp-versus-vnp-conjecture.md)

## Sources

- P. Chatterjee, M. Kumar, A. She and B. L. Volk, "Quadratic lower bounds for algebraic branching programs and formulas", Computational Complexity 31(2) (2022), Article 8, [doi:10.1007/s00037-022-00223-8](https://doi.org/10.1007/s00037-022-00223-8) (main theorem, stated in the abstract and Section 1).
