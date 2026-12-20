/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GliomaCombinedTherapy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Tests for the glioma model under chemotherapy and anti-angiogenic therapy.

The main parameter set `P₁` gives the 34 rates pairwise distinct values (with `q₀ = 3 / 2` and
`y₀ = 5 / 2`). The field is evaluated at a state with all agents present, at a state with no
agents (`q = y = 0`, where both Heaviside factors vanish), at a state with growing glial cells
(`g₁' > 0`, where the neuron-loss term vanishes), at a state with chemotherapy but no
anti-angiogenic agent and at a state with slowly declining glial cells (`g₁' = -9 / 32`, where the
neuron-loss term acts). The Jacobian at `E₀` is computed entry by entry; it is Hurwitz for `P₁`
and stops being Hurwitz when any one of the four stability conditions is broken. Forward
solutions are tested on a parameter set `P₀` whose field is linear in the agents: the curve with
chemotherapy level `1 + e^{-2t}` is a solution, so is the same curve altered before time `-1`,
and the curve that jumps from `0` to it at time `0` is not. -/

@[expose] public section

open Domains.Biology.CancerGenomics.GliomaCombinedTherapy Set Filter

namespace DomainsTest.Biology.CancerGenomics.GliomaCombinedTherapy

/-- Pairwise distinct rates with `q₀ = 12 / 8 = 3 / 2` and `y₀ = 15 / 6 = 5 / 2`. -/
noncomputable def P₁ : Params where
  p₁ := 2
  p₂ := 3
  p₃ := 5
  p₄ := 1
  β₁ := 11
  β₂ := 13
  β₃ := 17
  τ := 19
  u := 23
  ρ := 29
  μ := 31
  α := 37
  d₁₀ := 41
  d₁₁ := 43
  d₁₂ := 47
  d₂₀ := 53
  d₂₁ := 59
  d₂₂ := 61
  d₄ := 67
  d₅₀ := 71
  d₅₁ := 73
  d₅₂ := 79
  a₁ := 83
  a₂ := 89
  a₄ := 97
  a₅ := 101
  φ := 12
  ψ := 8
  c₁ := 109
  c₂ := 113
  c₄ := 127
  c₅ := 131
  δ := 15
  γ := 6

/-- A state with all seven populations present and distinct. -/
noncomputable def x₁ : Fin 7 → ℝ := ![2, 3, 5, 7, 11, 13, 17]

/-- A state without either agent: `q = y = 0`. -/
noncomputable def x₂ : Fin 7 → ℝ := ![1 / 2, 3, 5, 7, 1, 0, 0]

/-- A state with growing glial cells (`g₁' = 1 / 2 > 0` for `P₁`) and neurons present. -/
noncomputable def x₃ : Fin 7 → ℝ := ![1 / 2, 0, 0, 0, 1, 0, 0]

/-- A state with chemotherapy (`q = 13`) but no anti-angiogenic agent (`y = 0`). -/
noncomputable def x₄ : Fin 7 → ℝ := ![2, 3, 5, 7, 11, 13, 0]

/-- A state with slowly declining glial cells (`g₁' = -9 / 32` for `P₁`) and neurons present. -/
noncomputable def x₅ : Fin 7 → ℝ := ![9 / 8, 0, 0, 0, 1, 0, 0]

/-! ### The kill rates and the field -/

example : P₁.d₁ 2 3 = 268 := by norm_num [Params.d₁, P₁]

example : P₁.d₂ 2 3 = 354 := by norm_num [Params.d₂, P₁]

example : P₁.d₅ 2 3 = 454 := by norm_num [Params.d₅, P₁]

example : P₁.glialRate x₁ = -(44966 / 85) := by
  norm_num [Params.glialRate, Params.d₁, P₁, x₁]

/-- The field with both agents present. -/
example : P₁.field x₁ =
    ![-(44966 / 85), -(5317551 / 6164), -(14907 / 67), 13451 / 104, -(296161217 / 1360),
    -(74556379 / 218960), -(24161 / 104)] := by
  funext i
  fin_cases i <;>
    norm_num [Params.field, Params.glialRate, Params.d₁, Params.d₂, Params.d₅, P₁, x₁,
      Set.indicator_apply]

/-- Without agents both Heaviside factors are `F 0 = 0`. -/
example : P₁.field x₂ = ![-(87 / 2), -(1479 / 134), -(2545 / 134), 206, -(3219 / 2), 12, 15] := by
  funext i
  fin_cases i <;>
    norm_num [Params.field, Params.glialRate, Params.d₁, Params.d₂, Params.d₅, P₁, x₂,
      Set.indicator_apply]

/-- With `g₁' > 0` the neuron-loss term `α g₁' F(-g₁') g₅` vanishes. -/
example : P₁.field x₃ = ![1 / 2, 0, 0, 0, 0, 12, 15] := by
  funext i
  fin_cases i <;>
    norm_num [Params.field, Params.glialRate, Params.d₁, Params.d₂, Params.d₅, P₁, x₃,
      Set.indicator_apply]

/-- With chemotherapy but no anti-angiogenic agent only `F(q) = 1`. -/
example : P₁.field x₄ =
    ![-(24192 / 85), -(1035801 / 3082), -(5192 / 67), 206, -(554921169 / 4760),
    -(74556379 / 218960), 15] := by
  funext i
  fin_cases i <;>
    norm_num [Params.field, Params.glialRate, Params.d₁, Params.d₂, Params.d₅, P₁, x₄,
      Set.indicator_apply]

/-- A glial decline slower than `1` (`g₁' = -9 / 32`) already drives the neuron-loss term
`α g₁' F(-g₁') g₅`. -/
example : P₁.field x₅ = ![-(9 / 32), 0, 0, 0, -(333 / 32), 12, 15] := by
  funext i
  fin_cases i <;>
    norm_num [Params.field, Params.glialRate, Params.d₁, Params.d₂, Params.d₅, P₁, x₅,
      Set.indicator_apply]

/-! ### The glioma-free equilibrium and its Jacobian -/

example : P₁.q₀ = 3 / 2 := by norm_num [Params.q₀, P₁]

example : P₁.y₀ = 5 / 2 := by norm_num [Params.y₀, P₁]

example : P₁.gliomaFree = ![0, 0, 0, 0, 0, 3 / 2, 5 / 2] := by
  norm_num [Params.gliomaFree, Params.q₀, Params.y₀, P₁]

example : P₁.field P₁.gliomaFree = 0 :=
  P₁.field_gliomaFree (by norm_num [P₁]) (by norm_num [P₁])

/-- The Jacobian at `E₀` for `P₁`, entry by entry. -/
example : P₁.jacobian = !![-(287 / 332), 0, 0, 0, 0, 0, 0;
      0, -(18677 / 356), 0, 0, 0, 0, 0;
      0, 23, -24, 0, 0, 0, 0;
      0, 31, 31, -(141 / 194), 0, 0, 0;
      0, 0, 0, 0, -(1611 / 404), 0, 0;
      -(327 / 166), -(339 / 178), 0, 0, -(393 / 202), -8, 0;
      0, 0, 0, -(635 / 194), 0, 0, -6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Params.jacobian, Params.d₁, Params.d₂, Params.d₅, Params.q₀, Params.y₀, P₁]

example : (-24 : ℝ) ∈ spectrum ℝ P₁.jacobian := by
  rw [Params.mem_spectrum_jacobian_iff]
  norm_num [P₁]

example : (0 : ℝ) ∉ spectrum ℝ P₁.jacobian := by
  rw [Params.mem_spectrum_jacobian_iff]
  norm_num [Params.d₁, Params.d₂, Params.d₅, Params.q₀, Params.y₀, P₁]

/-- `P₁` satisfies the four stability conditions, so its Jacobian at `E₀` is Hurwitz. -/
example : P₁.jacobian.IsHurwitz := by
  rw [P₁.isHurwitz_jacobian_iff (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])]
  norm_num [Params.d₁, Params.d₂, Params.q₀, Params.y₀, P₁]

/-- Raising `p₁` to `3` breaks only the glial condition `p₁ < d₁(0, y₀) q₀ / a₁ = 951 / 332`. -/
example : ¬ ({ P₁ with p₁ := 3 } : Params).jacobian.IsHurwitz := by
  rw [Params.isHurwitz_jacobian_iff _ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])]
  norm_num [Params.d₁, Params.d₂, Params.q₀, Params.y₀, P₁]

/-- Raising `p₂` to `60` breaks only the sensitive-glioma condition. -/
example : ¬ ({ P₁ with p₂ := 60 } : Params).jacobian.IsHurwitz := by
  rw [Params.isHurwitz_jacobian_iff _ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])]
  norm_num [Params.d₁, Params.d₂, Params.q₀, Params.y₀, P₁]

/-- Raising `p₃` to `30 > ρ = 29` breaks only the resistant-glioma condition. -/
example : ¬ ({ P₁ with p₃ := 30 } : Params).jacobian.IsHurwitz := by
  rw [Params.isHurwitz_jacobian_iff _ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])]
  norm_num [Params.d₁, Params.d₂, Params.q₀, Params.y₀, P₁]

/-- Raising `p₄` to `2 > d₄ y₀ / a₄ = 335 / 194` breaks only the endothelial condition. -/
example : ¬ ({ P₁ with p₄ := 2 } : Params).jacobian.IsHurwitz := by
  rw [Params.isHurwitz_jacobian_iff _ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])]
  norm_num [Params.d₁, Params.d₂, Params.q₀, Params.y₀, P₁]

/-- The endothelial condition in the source's form: `δ = 15 > p₄ γ a₄ / d₄ = 582 / 67`. -/
example : P₁.p₄ * P₁.γ * P₁.a₄ / P₁.d₄ < P₁.δ := by
  rw [← P₁.p₄_lt_iff (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])]
  norm_num [Params.y₀, P₁]

/-- For `P₁`, forward solutions near `E₀` decay to it exponentially. -/
example : ∃ r C κ : ℝ, 0 < r ∧ 0 < C ∧ 0 < κ ∧ ∀ x : ℝ → Fin 7 → ℝ, P₁.IsSolution x →
    ‖x 0 - P₁.gliomaFree‖ < r → ∀ t, 0 ≤ t →
      ‖x t - P₁.gliomaFree‖ ≤ C * Real.exp (-(κ * t)) * ‖x 0 - P₁.gliomaFree‖ :=
  P₁.gliomaFree_decay (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])
    (by norm_num [Params.d₁, Params.q₀, Params.y₀, P₁])
    (by norm_num [Params.d₂, Params.q₀, Params.y₀, P₁]) (by norm_num [P₁])
    (by norm_num [Params.y₀, P₁])

/-! ### Forward solutions -/

/-- Only the agents act: `φ = 2`, `ψ = 2`, `δ = 6`, `γ = 3` and unit Holling constants; every
other rate is `0`, so the field is `(0, 0, 0, 0, 0, 2 - 2 q, 6 - 3 y)`. -/
noncomputable def P₀ : Params where
  p₁ := 0
  p₂ := 0
  p₃ := 0
  p₄ := 0
  β₁ := 0
  β₂ := 0
  β₃ := 0
  τ := 0
  u := 0
  ρ := 0
  μ := 0
  α := 0
  d₁₀ := 0
  d₁₁ := 0
  d₁₂ := 0
  d₂₀ := 0
  d₂₁ := 0
  d₂₂ := 0
  d₄ := 0
  d₅₀ := 0
  d₅₁ := 0
  d₅₂ := 0
  a₁ := 1
  a₂ := 1
  a₄ := 1
  a₅ := 1
  φ := 2
  ψ := 2
  c₁ := 0
  c₂ := 0
  c₄ := 0
  c₅ := 0
  δ := 6
  γ := 3

theorem P₀_field (x : Fin 7 → ℝ) : P₀.field x = ![0, 0, 0, 0, 0, 2 - 2 * x 5, 6 - 3 * x 6] := by
  funext i
  fin_cases i <;> simp [Params.field, Params.glialRate, Params.d₁, Params.d₂, Params.d₅, P₀]

/-- No cells, chemotherapy level `q(t) = 1 + e^{-2t}` and anti-angiogenic level `y ≡ 2`. -/
noncomputable def relax (t : ℝ) : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 1 + Real.exp (-2 * t), 2]

theorem hasDerivAt_relax (t : ℝ) : HasDerivAt relax (P₀.field (relax t)) t := by
  have hq : HasDerivAt (fun s => 1 + Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-2)).exp).const_add 1 using 1
    ring
  rw [P₀_field, hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · change HasDerivAt (fun s => 1 + Real.exp (-2 * s)) (2 - 2 * (1 + Real.exp (-2 * t))) t
    convert hq using 1
    ring
  · change HasDerivAt (fun _ => (2 : ℝ)) (6 - 3 * 2) t
    convert hasDerivAt_const t (2 : ℝ) using 1
    norm_num

/-- `relax` is a forward solution. -/
example : P₀.IsSolution relax := fun t _ => hasDerivAt_relax t

/-- Changing `relax` before time `-1` keeps a forward solution. -/
example : P₀.IsSolution (fun t => if t < -1 then 0 else relax t) := by
  intro t ht
  have hev : (fun s => if s < -1 then (0 : Fin 7 → ℝ) else relax s) =ᶠ[nhds t] relax := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < t by linarith)] with s hs
    simp [not_lt.2 (le_of_lt hs)]
  have := (hasDerivAt_relax t).congr_of_eventuallyEq hev
  simpa [not_lt.2 (show (-1 : ℝ) ≤ t by linarith)] using this

/-- The curve equal to `0` before time `0` and to `relax` from time `0` on is not a forward
solution. -/
example : ¬ P₀.IsSolution (fun t => if t < 0 then 0 else relax t) := by
  intro h
  have hc := (h 0 le_rfl).continuousAt
  have h5 : ContinuousAt (fun t => (if t < 0 then (0 : Fin 7 → ℝ) else relax t) 5) 0 :=
    (continuous_apply 5).continuousAt.comp hc
  rw [Metric.continuousAt_iff] at h5
  obtain ⟨ε, hε, hball⟩ := h5 1 one_pos
  have hlt : -(ε / 2) < 0 := by linarith
  have := hball (x := -(ε / 2)) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
  simp [hlt, relax, Real.dist_eq] at this
  norm_num at this

end DomainsTest.Biology.CancerGenomics.GliomaCombinedTherapy
