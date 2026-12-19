# Primes obtained by contraction along a surjective ring map

Let $f:R\to S$ be a surjective unital homomorphism of commutative rings. The set of contractions of prime ideals of $S$ is exactly the zero locus of the kernel:

$$
\{f^{-1}(\mathfrak q):\mathfrak q\in\operatorname{Spec}(S)\}
=\{\mathfrak p\in\operatorname{Spec}(R):\ker f\subseteq\mathfrak p\}.
$$

For $S$ the zero ring both sets are empty.

## Sources

- The Mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`range_comap_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/RingHom.lean#L232) in `Mathlib.RingTheory.Spectrum.Prime.RingHom`.
