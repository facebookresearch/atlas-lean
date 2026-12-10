# Hecke Family

A family of operators on the modular forms of weight `k` on `Γ₁(N)`: for a prime `p ∤ N`,
the classical `T_p` (`ModularForm.heckeTGamma1`) on the forms of type `(k, ε)`, composed with a
projection onto them along a chosen complement; `0` when `p` is not a prime or divides `N`. It is
defined for every `k : ℕ` and satisfies `IsHeckeFamily` for `k ≥ 1` (`isHeckeFamily_heckeFamily`);
in weight `0` the classical coefficient has the factor `p^{-1}`, while `IsHeckeFamily` has `p^0`,
the truncated `k - 1` being `0`.
