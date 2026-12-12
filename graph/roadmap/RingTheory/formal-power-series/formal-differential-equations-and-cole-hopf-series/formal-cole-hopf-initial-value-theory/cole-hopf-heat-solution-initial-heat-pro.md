# Solving Burgers by the Cole–Hopf method

Let `K` be a field of characteristic zero, let
`x ≠ t`, and let `ν ≠ 0`. For every formal power series `v`, applying Cole–Hopf to the heat
construction with initial profile `initialHeatProfile ν x v` gives the canonical Burgers series:
`coleHopf ν x (heatSolution ν t x (initialHeatProfile ν x v))` equals
`Causal.solution t (burgersRhs ν x) v`.

Here `coleHopf ν x φ = -2ν (∂φ/∂X_x) φ⁻¹`; `heatSolution ν t x b` is the formal solution of
`∂φ/∂X_t = ν ∂²φ/∂X_x²` with time-zero slice `b`; `initialHeatProfile ν x v` is the formal solution
of `∂b/∂X_x = -(2ν)⁻¹ v b` with spatial zero slice `1`; and `Causal.solution t (burgersRhs ν x) v`
is the formal solution of `∂u/∂X_t = ν ∂²u/∂X_x² - u ∂u/∂X_x` with time-zero slice `v`.
