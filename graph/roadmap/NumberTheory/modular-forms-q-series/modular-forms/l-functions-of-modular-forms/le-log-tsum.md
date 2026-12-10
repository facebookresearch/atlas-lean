# Rankin's local inequality

Let `α β : ℂ` and `t ≥ 0` with `|αβ| t < 1`. If
`S = ∑_r |h_r(α, β)|² t ^ r` converges, where `h_r(α, β) = ∑_{i + j = r} α ^ i β ^ j`, then
`|α + β|² t + log (1 - |αβ|² t²) ≤ log S`.

For the eigenvalue `a_p = α + β` of a Hecke eigenform, `αβ = ε(p) p^{k-1}` and `t = p^{-s}`, `S`
is the local factor at `p` of `∑_n |Λ(n)|² n^{-s}`. By the local identity
`S · D = 1 - |αβ|² t²` with `D = (1 - |α|² t)(1 - |β|² t)|1 - α conj(β) t|²` (`tsum_norm_sq_mul`,
from `PowerSeries.mk_completeHomogeneousTwo_mul`), `log S - log (1 - |αβ|² t²) = -log D`, and
`-log D ≥ |α + β|² t` by `MetaMathlibExt.RankinLocal.exists_inv_four_factors_eq_exp`.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Démonstration 5.2, pp. 518–519 (the coefficients `|Tr(φ_p^m)|²/m` of `log L(s)`).
