# Indecomposable invariants and the coinvariant cutoff

Fix a finite group $G$, a field $F$ in which $|G|$ is invertible, and a finite-dimensional
$F$-representation $V$ of $G$. Write $S=F[V]=\operatorname{Sym}_F(V^*)$ with its polynomial grading,
$R=S^G$ and $R_+=\bigoplus_{j\ge 1}R_j$. A homogeneous invariant of positive degree is
*decomposable* if it lies in $R_+^2$, the $F$-span of products of two positive-degree invariants.

Let $d=d_G(V)$ be the [top degree](top-degree.md) of the polynomial coinvariant algebra
$S/I_G(V)$, where $I_G(V)=S R_+$ is the [Hilbert ideal](hilbert-ideal.md). Then every homogeneous
invariant of degree greater than $d+1$ is decomposable. In particular the
[Noether number](noether-numbers.md) of this representation satisfies

$$
\beta_F(G,V)\le d_G(V)+1.
$$

The shift by one is necessary even for the trivial action on a line: the coinvariant algebra has
top degree zero and the invariant algebra needs a generator of degree one.

## Depends on

- [Noether numbers for a representation and its group over a fixed field](noether-numbers.md)
- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [Top degree of the coinvariant algebra](top-degree.md)
- [The fixed subring of a degree-preserving action is graded](../invariants-of-finite-groups/grading-of-the-fixed-subring.md)

## Proof depends on

- [Detecting top degree by monomials in the Hilbert ideal](monomial-cutoff.md)
- [Averaging over a finite group projects onto the fixed submodule](../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/finite-group-averaging-projection.md)
- [The relative-transfer degree bound](../finiteness-of-rings-of-invariants/groups-with-large-noether-number/relative-transfer-degree-bound.md), with the trivial subgroup and $k=1$

## Expansion

Distinguish membership in the Hilbert ideal of $S$ from decomposability in $R$. Account for the
positive degrees of both invariant factors and the passage from decomposability to generation.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2),
  arXiv:1211.1876v2 (12 November 2012), §2, Theorem 1 and its proof, p. 3 (not read; unverified),
  for the comparison of generator degree and coinvariant top degree. Published in
  *International Mathematics Research Notices* 2014, 6079–6093.
- The decomposition argument and the degree-one example are derived here.
