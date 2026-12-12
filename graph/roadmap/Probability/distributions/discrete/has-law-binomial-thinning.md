# Law of a binomially thinned count

If the pair `(Y, Z)` of counts has the joint law
`ν ⊗ₘ binomialKernel b` under `P`, that is, `Y ~ ν` and `Z ∣ Y ~ Binomial(Y, b)` for some
s-finite `ν` and `b ∈ [0, 1]`, then `Z` has law `binomialThinning b ν`.
