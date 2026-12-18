# Prime Majorant

The majorizing measure `ν_{W, b, R} : ZMod N → ℝ` (Conlon–Fox–Zhao, Proposition 8.4,
Eq. (26)). On the strict upper half-interval `{n : ZMod N | N / 2 < n.val}`, `primeMajorant W b R n`
equals `(Nat.totient W / (W * cChi * Real.log R)) * (smoothDivisorSum R (W * n.val + b)) ^ 2`;
outside it, it equals `1`. It takes values in `[0, ∞)` when `1 < R` (`primeMajorant_nonneg`).
