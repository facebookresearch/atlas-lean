# Inverse image of a basic open under contraction of primes

Let $f:R\to S$ be a unital homomorphism of commutative semirings. On prime spectra with the Zariski topology, let $f^*$ send a prime of $S$ to its preimage in $R$. For each $x\in R$ the inverse image as an open subset is

$$
(f^*)^{-1}(D_R(x))=D_S(f(x)),
$$

where $D$ consists of those primes not containing the indicated element. For $x=0$ both opens are empty.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PrimeSpectrum.comap_basicOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L609) in `Mathlib.RingTheory.Spectrum.Prime.Topology`.
