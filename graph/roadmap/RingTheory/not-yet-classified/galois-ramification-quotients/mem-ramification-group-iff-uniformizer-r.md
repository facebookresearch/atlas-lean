# Higher ramification groups through a uniformizer

**Higher ramification groups through a uniformizer** (Fontaine–Ouyang, §1.3.1, p. 22,
Proposition 1.62). Let `A` be a discrete valuation ring, complete for its maximal ideal, with
fraction field `K` and perfect residue field, let `L / K` be a finite Galois extension with group
`G = Gal(L/K)`, and let `B` be the integral closure of `A` in `L`, a discrete valuation ring by
`IsIntegralClosure.isDiscreteValuationRing_of_isAdicComplete`, on which `G` acts by ring
automorphisms compatibly with its action on `L`. Let `G_i` be the lower ramification groups at the
maximal ideal `𝔪_B`, `ϖ` a uniformizer of `B` and `U_L^i = 1 + 𝔪_B ^ i` for `i ≥ 1`. For
`σ ∈ G_0` and `i ≥ 1`, `σ ∈ G_i` if and only if `σ(ϖ)/ϖ ≡ 1 mod 𝔪_B ^ i`, if and only if
`σ(ϖ)/ϖ ∈ U_L^i`. The hypothesis `i ≥ 1` is the source's; the proof does not use it, as both
equivalences also hold for `i = 0`.
