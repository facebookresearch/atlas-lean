# Admissible data for Tate's local zeta integrals

The convergence and character
conditions of Tate's local functional equation: `K` is totally disconnected, so that the
locally constant test functions are its Schwartz--Bruhat functions and `mulMeasure μ` gives
`{0}` mass zero (`mulMeasure_singleton_zero`); `ψ` is a continuous nontrivial additive
character; `χ` is a continuous character of `Kˣ`; and for every test function `f` the
integrands of `Z(f, χ, s)` and `Z(f̂, χ⁻¹, 1 - s)`, with `f̂ = tateFourier ψ μ f`, are
integrable for `mulMeasure μ`, so both zeta integrals converge absolutely. The classical theory
takes `ψ` unitary; on a nonarchimedean local field every continuous additive character is. On
a nonarchimedean local field, for a continuous, nontrivial unitary `ψ` and a continuous unitary
`χ`, both integrals converge for every test function when `0 < re s < 1` (Tate's thesis, §2.4;
Theorem 4.18(a) of Poonen's notes, applied to `f` and to `f̂`). On other totally disconnected
fields they can diverge, for instance on `ℚ` with the discrete topology. Outside the range of
absolute convergence Tate's zeta integrals and gamma factor are defined by meromorphic
continuation, which this API does not cover; there the Bochner integrals can be `0` although the
integrals diverge, as for the trivial `χ` at `s = 0` and the indicator of the valuation ring.
