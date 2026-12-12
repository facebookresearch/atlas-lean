# Exists int tangent Angle add sub

Let `γ : ℝ → ℝ²` be a plane curve whose velocity never vanishes and is periodic with period
`L` (`γ'(t + L) = γ'(t)` for all `t`). Then there is an integer `k` such that every continuous
tangent angle `θ` of `γ` satisfies `θ(t + L) - θ(t) = 2πk` for every `t`. When `γ` has a continuous
tangent angle (for instance when its velocity is continuous,
`PlaneCurve.exists_isContinuousTangentAngle`), `k` is unique: it is the rotation index of `γ` over
a period. Otherwise the statement holds for every `k`.
