# Iwasawa decomposition of real reductive Lie groups

**Lie group form.** Let $G$ be a real Lie group with finitely many connected components. Suppose a Lie group
homomorphism $\iota:G\to\mathrm{GL}_d(\mathbb R)$ has finite kernel and closed, transpose-stable image. Set
$K=\iota^{-1}(\mathrm O(d))$. Write $\mathfrak g=\mathfrak k\oplus\mathfrak p$ for the decomposition of the Lie
algebra of $G$ into the $+1$ and $-1$ eigenspaces of the Cartan involution associated to $K$, respectively.

Choose a maximal abelian subspace $\mathfrak a$ of $\mathfrak p$. The restricted roots are the nonzero
linear forms $\alpha$ on $\mathfrak a$ for which the space

$$
\mathfrak g^\alpha=\{Y\in\mathfrak g:[X,Y]=\alpha(X)Y\text{ for every }X\in\mathfrak a\}
$$

is nonzero. Choose a positive system $\Sigma^+$ of these roots. Set $\mathfrak n=\bigoplus_{\alpha\in\Sigma^+}\mathfrak g^\alpha$,
$A=\exp(\mathfrak a)$ and $N=\exp(\mathfrak n)$. Multiplication is a diffeomorphism

$$
K\times A\times N\longrightarrow G,\qquad (k,a,n)\longmapsto kan.
$$

**Algebraic form.** Let instead $G=\mathbf G(\mathbb R)$ for a connected semisimple algebraic group
$\mathbf G$ over $\mathbb R$. Take any maximal compact subgroup $K$ of $G$ and use the Killing-orthogonal
complement of $\mathfrak k=\operatorname{Lie}(K)$ for $\mathfrak p$. With $A,N$ chosen as above, the same product
map is a homeomorphism. The Zariski closure $\mathbf L$ of $AN$ in $\mathbf G$ is maximal among connected
$\mathbb R$-trigonalizable subgroups, and $AN=\mathbf L(\mathbb R)^0$, the identity component in the usual real
topology. Here trigonalizability means that the group can be realized over $\mathbb R$ by upper triangular matrices.

## Depends on

- [Lie groups, exponentials and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md)
- [Linear algebraic groups and their rational points](../linear-algebraic-groups-over-local-fields.md)
- [Killing form](../../../Algebra/nonassociative-algebras/killing-form.md)
- [Relative roots and root spaces](../../../GroupTheory/linear-groups/relative-root-systems-and-root-subgroups.md), for the algebraic form
- [Diffeomorphism](../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md), with smoothness class $C^\infty$
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Compactness of the orthogonal group](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-orthogonal-group.md), for the matrix realization of the compact factor
- [Global Cartan product for linear reductive Lie groups](../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/global-cartan-product-for-linear-reductive-lie-groups.md), for the polar decomposition in its linear setting
- [Lie groups, exponentials and maximal compact subgroups](../../lie-and-topological-representations/lie-groups-exponential-map-and-maximal-compact-subgroups.md), for closed subgroups and conjugacy of maximal compact subgroups

## Expansion

Separate the restricted-root decomposition and the subgroup properties of $A$ and $N$ from global existence,
uniqueness and smooth dependence of the factors. For semisimple real forms, include the additive decomposition
and the compactness of the associated homogeneous space. Supply the passage to the finite-kernel setting
and, for the algebraic assertion, the compact quotient criterion of Borel and Tits, Proposition 9.3.

## Sources

- B. Krötz and H. Schlichtkrull, *Harmonic Analysis for Real Spherical Spaces*, Acta Math. Sinica (English Ser.) 34 (2018), 341–370, arXiv:1612.01841v2, p. 14 after Theorem 4.3, §5, p. 15 and §5.1, pp. 17–18 before Example 5.7 (group hypotheses, $K$, restricted roots and diffeomorphism).
- P. Etingof, *Lie Groups and Lie Algebras*, lecture notes, arXiv:2201.09397v5 (2026), §51.6, Theorem 51.14 and Exercise 51.15, p. 265 (real forms of complex semisimple groups) (not read; unverified).
- A. Borel and J. Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §8.1, p. 122, Proposition 9.3, pp. 126–127, and §§14.1, 14.7, pp. 146–148 (trigonalizability, connectedness convention in the compact quotient criterion, real topology and algebraic form).
