# The prime spectrum of a product is a disjoint union

Let $R$ and $S$ be commutative semirings with identity. Their prime spectra have the Zariski topology. There is a homeomorphism

$$
\operatorname{Spec}(R\times S)\longrightarrow
\operatorname{Spec}(R)\sqcup\operatorname{Spec}(S),
$$

with the disjoint-union topology on the right. Its inverse on the $R$-component takes a prime ideal $P$ to its inverse image $P\times S$ under the first projection. On the $S$-component it takes $Q$ to $R\times Q$ under the second projection.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, Lemma 10.21.2, <https://stacks.math.columbia.edu/tag/00ED>, for commutative rings and the map from the disjoint union; the pinned homeomorphism is oriented in the opposite direction and also covers semirings.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [PrimeSpectrum.primeSpectrumProdHomeo](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L482 "PrimeSpectrum.primeSpectrumProdHomeo"), [PrimeSpectrum.primeSpectrumProd_symm_inl](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L445 "PrimeSpectrum.primeSpectrumProd_symm_inl"), [PrimeSpectrum.primeSpectrumProd_symm_inr](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L449 "PrimeSpectrum.primeSpectrumProd_symm_inr").
