# Infinitely many primes have a place of degree one in a number field

**Infinitely many primes have a place of degree one in a number field**, assuming the
Chebotarev density theorem in the form `UniformBoundModL.ChebotarevDensity`: for every
`φ : Gal(ℚ̄/ℚ) →* G` with open kernel, every subset `C ⊆ G` stable under conjugation and every
finite set `S` of natural numbers, the ratio `(∑_{p ∈ X} p^{-s}) / (∑_p p^{-s})` of sums over
primes, for `X = frobPrimes φ C S`, tends to
`|C ∩ φ(Gal(ℚ̄/ℚ))| / |φ(Gal(ℚ̄/ℚ))|` as `s → 1⁺`, where `frobPrimes φ C S` is the set of `p ∉ S`
having an arithmetic Frobenius element `σ` at a maximal ideal of `ℤ̄` over `p` with `φ σ ∈ C`.
Under this hypothesis, for every number field `K` there are infinitely many primes `p` with a
surjective ring homomorphism `𝓞 K → ℤ/pℤ`, that is, with a place of `K` of degree one above `p`.

The proof is worked out here. Fix an embedding `τ : K → ℚ̄` and let `M` be the normal closure of
`τ(K)` in `ℚ̄`. Applied to the quotient map onto `Gal(ℚ̄/ℚ)` modulo the fixing subgroup of `M` and
to `C = {1}`, the hypothesis gives a positive limit for the primes with an arithmetic Frobenius
element fixing `M`, while for a finite set of primes the ratio tends to `0` because
`∑_p p^{-s} → ∞` as `s → 1⁺`; at such a prime the Frobenius condition `τ(x)^p ≡ τ(x)` makes the
residue map of `𝓞 K` land in `ℤ/pℤ` (`exists_surjective_of_frob`). The theorem does not say
that these primes split completely in `K`.
