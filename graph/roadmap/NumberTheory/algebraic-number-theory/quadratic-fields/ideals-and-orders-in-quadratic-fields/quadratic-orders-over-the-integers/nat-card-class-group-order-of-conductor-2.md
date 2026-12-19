# Cox's Theorem 7.24 for imaginary quadratic orders, with the unit index evaluated

Let `K`
be an imaginary quadratic field, `f ≥ 1` and `O = ℤ + f𝒪_K`. Then there is a natural number
`e ∈ {1, 2, 3}`, with `e = 1` for `f = 1` and `2e = #𝒪_Kˣ` for `f ≥ 2`, such that
`h(O) · e = h(𝒪_K) · f ∏_{p ∣ f} (1 - χ(p)/p)`, where
`χ(p) = NumberField.quadraticSplittingSign K p`.

The statement asserts only that such an `e` exists. The proof takes for `e` the unit index
`[𝒪_Kˣ : Oˣ]`; that this index satisfies the formula is
`NumberField.natCard_classGroup_orderOfConductor`, and that it has the three properties is
`NumberField.index_units_orderOfConductor`.
