# The Fricke FE-pair

**The Fricke FE-pair** of a weight-two cusp form `f` on `Γ₀(N)`, `N ≥ 1`: the functions
`t ↦ f(it/√N)` and `t ↦ (f ∣[2] W_N)(it/√N)` on `t > 0`, with `W_N = !![0, -1; N, 0]`
(`CuspForm.fricke N 2 f`), as a Mathlib `WeakFEPair` of weight `2`, root number `-1` and constant
terms `0`; its functional equation is `f(i/(√N t)) = -t² (f ∣[2] W_N)(it/√N)`.
