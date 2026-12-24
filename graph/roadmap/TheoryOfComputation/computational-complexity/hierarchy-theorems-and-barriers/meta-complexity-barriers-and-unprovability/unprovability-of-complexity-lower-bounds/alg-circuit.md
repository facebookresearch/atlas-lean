# Alg Circuit

The polynomial system `AlgCircuit(f,s,ℓ)` over `𝔽₂` (Definition 3.1 of Garlík, Gryaznov, Lu,
Santhanam and Tzameret, arXiv:2610.33938v1 (2026)), for gates `v`, inputs `b` of `v` and gates `w`
(all in `Fin s`), input variables `u_j` (`j : Fin n`) and monomials `m` of total degree at most
`ℓ`. Read as equations `p = 0`, its polynomials state: if the `b`th input of `v` is a constant
(`constantMask v b = 1`), `inputCoefficient m v b` is `inputConstant v b` for the constant
monomial and `0` for every other `m`; if it is a variable (`variableMask v b = 1`), no two
`inputVariable v b j` are `1`, their sum is `1`, and if `inputVariable v b j = 1` then
`inputCoefficient m v b` is `1` for `m = u_j` and `0` for every other `m`; if it is a gate
(`inputType v b = 1`), no two `inputNode v b w` with `w < v` are `1`, their sum over `w < v` is
`1`, and if `inputNode v b w = 1` for some `w < v` then `inputCoefficient m v b` is
`coefficient m w`; if `v` is a `+` gate (`gateType v = 0`), `coefficient m v` is the sum of
`inputCoefficient m v b` over all `b`; if `v` is a `×` gate (`gateType v = 1`),
`coefficient m v` is the sum, over the tuples `t` of monomials for the first `min ℓ s` inputs
whose exponents add up to that of `m`, of the product of `inputCoefficient (t b) v b` over those
inputs, times the product of `inputCoefficient (constantMonomial n ℓ) v b` over the inputs
`b ≥ ℓ`; for such a gate, that product over a tuple `t` of total degree above `ℓ` is `0`, and
`inputCoefficient m v b = 0` for every input `b ≥ ℓ` and non-constant `m`; and the last gate
`v = s - 1` has `coefficient m v` equal to the coefficient of `m` in `f`. Gate and input indices
are zero-based, Boolean axioms are left to PCR, and for `s = 0` the system is empty.
