# Finitely many coefficients determine a cusp form on `Γ₁(N)`

For `N ≥ 1`, let `S` be the
space of cusp forms of weight `k` on `Γ₁(N)`, of finite dimension `r`
(`CuspForm.instFiniteDimensionalGamma1`). There are indices `0 < n 1 < ⋯ < n r` such that the map
`S → ℂ^r` sending `f` to the coefficients `a_{n 1}(f), …, a_{n r}(f)` of its period-`1`
`q`-expansion is a bijection. The coefficient maps separate the points of `S`, by the Sturm bound
(`ModularForm.sturm_bound_Gamma1`), so `r` of them give coordinates
(`Module.Dual.exists_strictMono_bijective_of_forall_apply_eq_zero`); none of these is the constant
coefficient, which vanishes on cusp forms.
