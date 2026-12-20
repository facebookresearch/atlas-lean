# Adaptive Causal OSSS

OSSS inequality for monotonic measures (Duminil-Copin–Raoufi–Tassion, Ann. of Math. 189 (2019),
 Thm 1.1): for a finite set `E`, a positive weight `μ` on `{0, 1}^E` with total mass `1` that is
 monotonic (`IsMonotonicMeasure`: the conditional probability that a coordinate is open, given the
 states on a set of coordinates, is nondecreasing in those states) and a decision tree `T` whose
 `0`/`1` output `T.evalR` is nondecreasing, `Var_μ(T.evalR) ≤ ∑ₑ δₑ(T) Cov_μ(T.evalR, ω_e)`, where
 `δₑ(T)` is the `μ`-probability that `T` queries `e`.
