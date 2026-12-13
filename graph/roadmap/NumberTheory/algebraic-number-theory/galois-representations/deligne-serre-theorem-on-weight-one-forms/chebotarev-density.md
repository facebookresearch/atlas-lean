# Chebotarev Density

The Chebotarev density theorem for `ℚ`, as a proposition. For every group `G`, every
homomorphism `φ : Gal(ℚ̄/ℚ) → G` with open kernel (so that `φ(Gal(ℚ̄/ℚ))` is finite: it is the
Galois group of the finite Galois extension of `ℚ` cut out by the kernel), every subset `C ⊆ G`
stable under conjugation and every finite set `S` of natural numbers, let `X` be the set of
`p ∉ S` for which there are a maximal ideal `𝔭` of `ℤ̄` (the integral closure of `ℤ` in `ℚ̄`) with
`𝔭 ∩ ℤ = pℤ` and an arithmetic Frobenius element `σ` at `𝔭` with `φ(σ) ∈ C` (`frobPrimes φ C S`).
Then `X` has Dirichlet density `|C ∩ φ(Gal(ℚ̄/ℚ))| / |φ(Gal(ℚ̄/ℚ))|`:
`(∑_{p ∈ X} p^{-s}) / (∑_p p^{-s})`, the sums running over the primes (`primeRatio`), tends to that
ratio as `s → 1⁺`.

It is not proved here. It implies `FrobeniusFillsImage.ChebotarevFrob`
(`chebotarevFrob_of_chebotarevDensity`). Deligne–Serre use it in the proof of Lemme 8.3, p. 525.
