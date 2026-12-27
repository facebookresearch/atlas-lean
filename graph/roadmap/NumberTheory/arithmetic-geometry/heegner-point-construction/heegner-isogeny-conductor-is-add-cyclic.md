# The Heegner isogeny of conductor `n` is cyclic of degree `N`

Let `K ⊂ ℂ` be an imaginary
quadratic field, embedded by `σ : K →+* ℂ`, let `𝒩` be an ideal of `𝓞 K` with `𝓞 K ⧸ 𝒩` cyclic
of order `N`, and let `n ≠ 0` be prime to `N`. Let `𝒪ₙ = ℤ + n 𝓞 K` (the subring `R` of
`𝓞 K`, viewed in `K` as the `ℤ`-submodule `O`), let `𝒩ₙ = 𝒩 ∩ 𝒪ₙ`, and let
`𝒩ₙ⁻¹ = {x ∈ K : x 𝒩ₙ ⊆ 𝒪ₙ}` (`Ninv`, the quotient `O / 𝒩ₙ` of `ℤ`-submodules of `K`). Then
`σ(𝒪ₙ)` and `σ(𝒩ₙ⁻¹)` are lattices in `ℂ` (discrete `ℤ`-submodules spanning `ℂ` over `ℝ`) with
`σ(𝒪ₙ) ⊆ σ(𝒩ₙ⁻¹)`, the quotient `σ(𝒩ₙ⁻¹) / σ(𝒪ₙ)` is cyclic of order `N`, and the map
`ℂ / σ(𝒪ₙ) → ℂ / σ(𝒩ₙ⁻¹)` induced by the identity of `ℂ` is surjective with kernel
`σ(𝒩ₙ⁻¹) / σ(𝒪ₙ)`, cyclic of order `N`. Cyclicity forces `N ≠ 0`: `𝓞 K` has rank two, so
`𝒩 ≠ 0` and `𝓞 K ⧸ 𝒩` is finite. The source assumes `N ≠ 0`; this is derived here.

As for `n = 1` (`NumberField.FractionalIdeal.heegner_isogeny_isAddCyclic_ker`), the isogeny
`ℂ/𝒪ₙ → ℂ/𝒩ₙ⁻¹` is stated as this surjective homomorphism of quotient groups with finite cyclic
kernel; the complex structure of the tori is not stated. The invertibility of `𝒩ₙ`
(`comap_order_quotient_ringEquiv_zmod_and_mul_eq_span`) is not a hypothesis: the proof shows
`𝒩ₙ⁻¹ = 𝒪ₙ + n 𝒩⁻¹` directly.

## Sources

- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989), London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256, §3, p. 238 ("Consequently the elliptic curve $\mathbb{C}/\mathcal{O}_n$ (with its cyclic N-isogeny to $\mathbb{C}/\mathcal{N}_n^{-1}$) defines a complex point $x_n$ on $X_0(N)$."); the proof is written out here.
