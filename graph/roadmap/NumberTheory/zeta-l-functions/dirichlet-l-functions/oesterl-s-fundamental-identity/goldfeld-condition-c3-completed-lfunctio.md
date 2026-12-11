# Goldfeld's condition (C3) for `Λ(f, s) Λ(g, s)`

Let `N, Q ≥ 1` and let `f` and `g` be
weight-two cusp forms on `Γ₀(N)` and `Γ₀(Q)` that are eigenforms of the Fricke involutions,
`f ∣[2] W_N = ε_f f` and `g ∣[2] W_Q = ε_g g` (`CuspForm.fricke`), with `ε_f ε_g = 1`. Suppose
that `Λ(f, s) = (s - 1)³ H(s)` with `H` entire, where `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` is
the completed `L`-function (`CuspForm.completedLFunction`). Then `F(s) = Λ(f, s) Λ(g, s)` is
entire, of rapid decay at infinity in every vertical strip, satisfies `F(2 - s) = F(s)`, and
`F(s) = (s - 1)³ F₁(s)` with `F₁` entire: the (C3) hypotheses of
`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_fundamental_identity`.

The signs are Fricke eigenvalues, for which `Λ(f, 2 - s) = -ε_f Λ(f, s)`
(`CuspForm.completedLFunction_two_sub`); Oesterlé's sign `ε` in `f(-1/(Nτ)) = -ε N τ² f(τ)` is
`-ε_f`, and the product of the two signs is the same in both conventions. In Oesterlé's §4.1,
`g = f ⊗ χ`, whose sign is `χ(-N) ε(f) = ε(f)` (§2.2); the twist is not stated here.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 and §2.2 (p. 313), condition (C3) of §3 (p. 314) and §4.1, the proof of Proposition 2 (p. 319).
