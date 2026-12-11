# A relative top-degree bound from a normal subgroup

Let $H\trianglelefteq G$ with $G$ finite. Write $r=[G:H]$ and let $V$ be a finite-dimensional $F$-representation of $G$. If $r$ is invertible in $F$, then

$$d_G(V)+1\leq r\bigl(d_H(V)+1\bigr).$$

Here $d_H(V)$ uses the restricted action. The characteristic condition concerns the index $r$, not the full order of $G$.

## Depends on

- [Top degree of the coinvariant algebra](top-degree.md)
- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [Normal subgroup](../../../GroupTheory/group-basics/normal-subgroup.md)
- [Index of a subgroup](../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)

## Proof depends on

- [Detecting top degree by monomials in the Hilbert ideal](monomial-cutoff.md)
- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [Quotient group by a normal subgroup](../../../GroupTheory/group-basics/quotient-group.md), for the group $G/H$ acting on $F[V]^H$.

## Expansion

Proposition 3 applies the stable-ideal power containment of Lemma 2 to the positive-degree ideal of the subgroup invariant ring, with quotient group acting. The denominator condition is exactly invertibility of that quotient group’s order.

## Related results

- [Cosets act by automorphisms on the fixed subring](https://github.com/facebookresearch/atlas-lean/blob/e7563680a74ed85d88f2729cbc26a8c1a8fa41ff/graph/roadmap/RingTheory/invariant-theory/quotient-actions-on-fixed-rings/cosets-act-on-the-fixed-ring.md), for the quotient action used in this proof.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §2, Proposition 3 and proof, p. 4; Lemma 2, p. 3, is the cited proof input. Published in *International Mathematics Research Notices* 2014, 6079–6093.
