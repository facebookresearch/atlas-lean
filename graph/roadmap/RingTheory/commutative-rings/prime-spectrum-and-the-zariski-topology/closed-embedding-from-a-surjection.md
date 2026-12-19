# A surjective ring map induces a closed embedding of prime spectra

Let $f:R\to S$ be a surjective unital homomorphism of commutative rings. In the Zariski topologies the map

$$
\operatorname{Spec}(S)\longrightarrow\operatorname{Spec}(R),\qquad \mathfrak q\longmapsto f^{-1}(\mathfrak q)
$$

on prime ideals is a closed embedding: it is a homeomorphism onto its image with the subspace topology and the image is closed. This includes the empty spectrum of the zero ring.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PrimeSpectrum.isClosedEmbedding_comap_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L434) in `Mathlib.RingTheory.Spectrum.Prime.Topology`.
