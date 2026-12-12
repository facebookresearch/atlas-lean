# The class group of the order of conductor `n`, when `𝒪_Kˣ = {±1}`

Let `K` be a
number field with `[K : ℚ] ≥ 2` whose ring of integers `𝒪_K` has only the units `±1` (by
Dirichlet's unit theorem, exactly the imaginary quadratic fields other than `ℚ(i)` and `ℚ(√−3)`),
let `n ≥ 1` and `O = ℤ + n𝒪_K`. Then `Cl(O) → Cl(𝒪_K)` is surjective, its kernel is the image of
`NumberField.classGroupResidueHom : (𝒪_K/n𝒪_K)ˣ → Cl(O)`, `α mod n ↦ [α𝒪_K ∩ O]`, and the kernel
of `classGroupResidueHom` is the image of `(ℤ/nℤ)ˣ` (under `NumberField.intQuotientMapSpanNat`).
So `1 → (𝒪_K/n𝒪_K)ˣ / (ℤ/nℤ)ˣ → Cl(O) → Cl(𝒪_K) → 1` is exact.
