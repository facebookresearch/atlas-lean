# The `ℓ`-adic cyclotomic character is trivial on inertia at a valuation subring not lying over `ℓ`

**The `ℓ`-adic cyclotomic character is trivial on inertia at a valuation subring not lying
over `ℓ`.** Let `k` be a field, `ℓ` a prime (`Fact ℓ.Prime`), `A` a valuation subring of the
algebraic closure `k̄ = AlgebraicClosure k` that does not lie over `ℓ` (`¬ A.LiesOverPrime ℓ`:
`ℓ` is a unit of `A`), and `σ ∈ G_k` an element of the inertia subgroup of `A`
(`σ ∈ A.inertiaSubgroupIn k`). Then `Field.ellAdicCyclotomicCharacter k ℓ σ = 1`.

Classical case over `ℚ`: J. S. Milne, *Algebraic Number Theory*, version 3.08, Theorem 6.4 (c),
p. 99: a prime `p ∤ n` is unramified in `ℚ(ζ_n)`, so inertia at `p` fixes the `ℓ`-power roots of
unity for `p ≠ ℓ`.
