# The completed `L`-function

**The completed `L`-function** `Λ(f, s)` of a weight-two cusp form `f` on `Γ₀(N)`, `N ≥ 1`:
the `Λ` of the Fricke FE-pair `CuspForm.frickeFEPair N f`. It is
`N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` for every `s` (`CuspForm.completedLFunction_eq_mellin`) and
`N^{s/2} (2π)^{-s} Γ(s) L(f, s)` for `Re s > 2` (`CuspForm.completedLFunction_eq_LSeries`).
