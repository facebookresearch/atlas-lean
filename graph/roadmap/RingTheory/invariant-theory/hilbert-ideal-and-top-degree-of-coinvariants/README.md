# Hilbert ideal and top degree of coinvariants

Kill the positive-degree invariants in the polynomial ring of a finite-dimensional representation. The resulting graded quotient keeps track of the last degree in which a polynomial can survive. For a fixed finite group in nonmodular characteristic that degree is bounded independently of the representation. For repeated copies of a faithful representation in modular characteristic it instead tends to infinity.

## The quotient and its degrees

- [The Hilbert ideal of a finite group representation](hilbert-ideal.md)
- [The graded algebra of polynomial coinvariants](coinvariant-algebra.md)
- [Top degree of the coinvariant algebra](top-degree.md)
- [Detecting top degree by monomials in the Hilbert ideal](monomial-cutoff.md)
- [Noether numbers for a representation and its group over a fixed field](noether-numbers.md)
- [Dimension of the coinvariants is at least top degree plus one](dimension-and-top-degree.md)

## Comparing representations and groups

- [Restricting to a subgroup cannot increase the size of the coinvariants](restricting-the-group.md)
- [Passing to a subrepresentation cannot increase the size of the coinvariants](restricting-the-representation.md)
- [The top degree is subadditive on direct sums](direct-sum-bound.md)
- [A relative top-degree bound from a normal subgroup](normal-subgroup-index-bound.md)

## The characteristic matters

- [Noether numbers bound the top degree in nonmodular characteristic](nonmodular-degree-bound.md)
- [Top degree grows without bound on copies of a faithful modular representation](repeated-copies-in-modular-characteristic.md)

## Related results

- [The fixed subring of a group action](https://github.com/facebookresearch/atlas-lean/blob/d5e5adcbbd57c59eeab234ee7d9bb6ab2bb4464a/graph/roadmap/RingTheory/invariant-theory/invariants-of-finite-groups/fixed-subring.md) is the ring supplying the generators of the Hilbert ideal in the polynomial case.
- [Cosets act by automorphisms on the fixed subring](https://github.com/facebookresearch/atlas-lean/blob/e7563680a74ed85d88f2729cbc26a8c1a8fa41ff/graph/roadmap/RingTheory/invariant-theory/quotient-actions-on-fixed-rings/cosets-act-on-the-fixed-ring.md) is relevant when bounding the degree by the index of a normal subgroup.
- [Faithful action with the prescribed fixed base](https://github.com/facebookresearch/atlas-lean/blob/25e64440bc6ad1f17f677f57724930cac0aeee1c/graph/roadmap/RingTheory/invariant-theory/faithful-actions-and-invariant-fraction-fields/fixed-base-action.md) distinguishes faithfulness on a ring from a condition also prescribing its fixed scalars.
- [Poincaré series of the invariant ring](../poincar-series-of-modular-invariant-rings/poincare-series.md) records graded pieces of the invariant ring, rather than the last nonzero piece of the coinvariant quotient.

## Sources

- M. Kohls and M. Sezer, [*On the Top Degree of Coinvariants*](https://arxiv.org/pdf/1211.1876v2), arXiv:1211.1876v2 (12 November 2012), §1, pp. 1–2; §2, Theorem 1 and Proposition 3, pp. 3–4; §3, Lemmas 4–6, Theorem 8 and Lemma 9, pp. 5–6. Published in *International Mathematics Research Notices* 2014, 6079–6093.
