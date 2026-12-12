# Is Hecke Family

A family `T` of `ℂ`-linear operators on the modular forms of weight `k` on `Γ₁(N)` such that,
for every prime `p ∤ N`, `T p` maps forms of type `(k, ε)` on `Γ₀(N)` to forms of the same type,
with Deligne–Serre's `q`-coefficients (1.6.1): `c_n(T_p f) = c_{pn} + ε(p) p^{k-1} c_{n/p}`, the
last term present only when `p ∣ n` (`heckeCoeff`). Here `k - 1` is the truncated subtraction of
natural numbers: for `k ≥ 1` this is the formula of the classical `T_p`
(`isHeckeFamily_heckeFamily`), while for `k = 0` the factor is `ε(p)`, not the classical
`ε(p) p^{-1}`. The predicate puts no condition on `T p` when `p` is not a prime or divides `N`.
