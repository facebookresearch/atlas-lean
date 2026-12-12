# Moving one coset representative across the Petersson pairing

Let `p` be a prime not
dividing `N`, let `A` be an upper triangular integral matrix of determinant `p`, and let `f, g` be
cusp forms of weight `2` on `Γ₀(N)`. With `H = Γ₀(N) ⊓ ±Γ(p²)` and `D_H = gammaFundamentalSet H`,

`∫_{D_H} petersson 2 (f ∣ A) g = ∫_{D_H} petersson 2 f (g ∣ adj A)`,

where `petersson 2 F G τ = conj (F τ) * G τ * (Im τ)²`, `∣` is the weight-2 slash by the images in
`GL(2, ℝ)` of `A` and of its adjugate `adj A`, and the integrals are for the hyperbolic measure
`dx dy / y²` on `ℍ`.

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Lemma 5.22 (p. 76) and the remark after it (p. 77), at level one; the `Γ₀(N)` case is derived here. No source cited here states this step.
