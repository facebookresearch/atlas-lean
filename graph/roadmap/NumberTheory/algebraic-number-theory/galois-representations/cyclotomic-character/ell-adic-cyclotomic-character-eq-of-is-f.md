# The `ℓ`-adic cyclotomic character of a Frobenius at `q` for a valuation subring not lying over `ℓ` is `q`

**The `ℓ`-adic cyclotomic character of a Frobenius at `q` for a valuation subring not lying
over `ℓ` is `q`.** Let `k` be a field, `ℓ` a prime (`Fact ℓ.Prime`), `A` a valuation subring of
the algebraic closure `k̄ = AlgebraicClosure k` that does not lie over `ℓ`
(`¬ A.LiesOverPrime ℓ`: `ℓ` is a unit of `A`), `q : ℕ`, and `σ ∈ G_k` a Frobenius at `q` for `A`
(`A.IsFrobeniusAt σ q`: `σ` lies in the decomposition subgroup of `A` and acts on the residue
field of `A` by `x ↦ x ^ q`). Then `(Field.ellAdicCyclotomicCharacter k ℓ σ : ℤ_[ℓ]) = q`.

Classical case over `ℚ`: J. S. Milne, *Algebraic Number Theory*, version 3.08, Example 8.18,
p. 143: for a prime `p ∤ n`, the Frobenius element at `p` in `Gal(ℚ(ζ_n)/ℚ)` maps `ζ_n` to
`ζ_n ^ p`.
