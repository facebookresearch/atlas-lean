# Idempotents and clopen subsets of the prime spectrum

Let $R$ be a commutative ring with identity. Order its idempotents by $e\le f$ if $ef=e$. Order the subsets of $\operatorname{Spec}(R)$ that are both open and closed in the Zariski topology by inclusion. The map

$$
e\longmapsto D(e)=\{\mathfrak p\in\operatorname{Spec}(R):e\notin\mathfrak p\}
$$

is an order isomorphism. Its inverse assigns to a clopen subset $U$ the unique idempotent $e$ with $D(e)=U$.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, Lemma 10.21.3, <https://stacks.math.columbia.edu/tag/00EE>, for the bijection and uniqueness; the order structure is part of the pinned declaration.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [PrimeSpectrum.isIdempotentElemEquivClopens](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L1402 "PrimeSpectrum.isIdempotentElemEquivClopens"), [PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L1410 "PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply").
