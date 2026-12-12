# Monotone OSSSAssembly

OSSS inequality for monotonic measures: for a finite set `E`, a positive weight `μ` on
 `{0, 1}^E` with total mass `1` that is monotonic (`IsMonotonicMeasure`), an enumeration `σ` of `E`
 and a nondecreasing `f` with `0 ≤ f ≤ 1`, `Var_μ(f) ≤ ∑ₑ δₑ Cov_μ(f, ω_e)`, where
 `δₑ = revealAdapt μ σ f e` is the probability that the adaptive exploration of `f` along `σ`
 reveals `e`.
