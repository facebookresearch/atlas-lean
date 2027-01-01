# Detecting top coinvariant degree after adjoining a summand

Fix a finite group $G$ and a field $F$ in which $|G|$ is invertible. For a finite-dimensional
$F$-representation $V$ of $G$, let $d_G(V)$ be the [top degree](top-degree.md) of its polynomial
coinvariant algebra. Write $\beta_F(G,V)$ for the least degree bound for homogeneous generators
of $F[V]^G$ and $\beta_F(G)$ for the supremum of these [Noether numbers](noether-numbers.md).

For every such $V$ there exists a finite-dimensional $F$-representation $W$ of $G$ such that

$$
\beta_F(G,V\oplus W)\ge d_G(V)+1.
$$

In particular, for every $V$,

$$
\beta_F(G,V)\le d_G(V)+1\le\beta_F(G)\le |G|,
\qquad 1+\sup_V d_G(V)=\beta_F(G).
$$

Both suprema range over finite-dimensional representations of this same $G$ over this same $F$.
The inequality $\beta_F(G,V)\le d_G(V)+1$ can be strict for an individual $V$. The existence
assertion includes $d_G(V)=0$, when a trivial line suffices for $W$.

## Depends on

- [Noether numbers for a representation and its group over a fixed field](noether-numbers.md)
- [Top degree of the coinvariant algebra](top-degree.md)

## Proof depends on

- [Indecomposable invariants and the coinvariant cutoff](indecomposable-invariants-and-the-coinvariant-cutoff.md)
- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [The graded algebra of polynomial coinvariants](coinvariant-algebra.md)
- [Grading the quotient by a homogeneous ideal](../../commutative-rings/homogeneous-ideals-and-their-radicals/graded-algebra.md)
- [Maschke averaging preserves a retraction](../../../RepresentationTheory/finite-group-representations/maschke-averaging.md)
- [The dual of a representation](../../../RepresentationTheory/representations-of-groups/dual-of-a-representation.md)
- [Intertwining maps as fixed vectors in a space of linear maps](../../../RepresentationTheory/representations-of-groups/intertwining-maps-as-fixed-vectors.md)
- [The generalized Noether number](../finiteness-of-rings-of-invariants/groups-with-large-noether-number/generalized-noether-number.md)
- [The subgroup-index bound for generalized Noether numbers](../finiteness-of-rings-of-invariants/groups-with-large-noether-number/generalized-noether-subgroup-index.md), for the nonmodular Noether bound with the trivial subgroup and $k=1$

## Expansion

Separate the construction of an invariant of bidegree $(d_G(V),1)$ from the nonmodular Noether
bound. Track the two degrees separately when testing whether that invariant is decomposable.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2),
  arXiv:1211.1876v2 (12 November 2012), §2, Theorem 1 and its proof, p. 3 (not read; unverified),
  for the bounds, supremum identity and subsequent discussion. Published in
  *International Mathematics Research Notices* 2014, 6079–6093.
- The construction with an additional summand and the deductions over the fixed field are derived here.
