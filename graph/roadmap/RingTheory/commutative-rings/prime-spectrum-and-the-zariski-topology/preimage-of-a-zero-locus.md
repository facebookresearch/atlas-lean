# Inverse image of a zero locus under contraction of primes

Let $f:R\to S$ be a unital homomorphism of commutative semirings. Write $f^*:\operatorname{Spec}(S)\to\operatorname{Spec}(R)$ for contraction of primes, $\mathfrak q\mapsto f^{-1}(\mathfrak q)$. For any subset $T$ of $R$, including the empty set,

$$
(f^*)^{-1}(V_R(T))=V_S(f(T)),
$$

where $V$ denotes the set of primes containing the indicated subset and $f(T)$ is the set image.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PrimeSpectrum.preimage_comap_zeroLocus`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/RingHom.lean#L68) in `Mathlib.RingTheory.Spectrum.Prime.RingHom`.
