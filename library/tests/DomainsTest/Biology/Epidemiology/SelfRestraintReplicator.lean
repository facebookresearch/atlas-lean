/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SelfRestraintReplicator

/-!
# Tests for the replicator dynamics of self-restraint

Concrete values of `payoffMatrix`, `field` and `restPoint` for the parameters of the source's
figures; witnesses that the hypotheses of every clause of
`replicator_dynamics_of_self_restraint` are satisfiable: an interior asymptotically stable rest
point `x̂_0 = 28/55` with the declaration lowering it to `x̂_1 = 26/95`, a bistable case with
the unstable interior rest point `1/2`, and the degenerate case `η c = σ_ι ζ₁`; the criterion
of the declaration failing outside the interior regime; the comparative statics; the source's
form of the declaration's effect and of the statics in `σ` and `ρ`; and, with `ζ₀ < ζ₁`, an
interior stable case in which the declaration raises the share and the derivatives in `σ` and `ρ`
are positive.
-/

open Set MathlibExt.Dynamics.EquilibriumStability

namespace DomainsTest.Biology.Epidemiology.SelfRestraintReplicator

open Domains.Biology.Epidemiology.SelfRestraintReplicator

-- The parameters of the source's Figures 1 and 2: `u_out = 1`, `u_home = 1/20`, `η = 1`,
-- `c = 3/2`, `σ = 1/2`, `ζ₀ = 1/2`, `ζ₁ = 1/4` and `ρ = 3/2`.
noncomputable def figureParams : Params := ⟨1, 1 / 20, 1, 3 / 2, 1 / 2, 1 / 2, 1 / 4, 3 / 2⟩

-- A bistable case: `η c = 1/10 < σ ζ₁ = 1/2` and `Δ = 4/5`.
noncomputable def bistableParams : Params := ⟨1, 1 / 5, 1, 1 / 10, 1, 1, 1 / 2, 1⟩

-- A degenerate case: `η c = σ ζ₁ = 1/2` and `Δ = σ ζ₀ = 1`.
noncomputable def degenerateParams : Params := ⟨1, 0, 1, 1 / 2, 1, 1, 1 / 2, 1⟩

-- A case of the regime `η c > σ_ι ζ₁` with `Δ = 3 > (ζ₀ / ζ₁) η c = 2`.
noncomputable def largeGainParams : Params := ⟨3, 0, 1, 1, 1 / 4, 1, 1 / 2, 1⟩

-- A case with `ζ₀ = 1/10 < ζ₁ = 1`, outside the source's assumption `ζ₀ > ζ₁`: interior stable
-- rest points `x̂_0 = 11/30` and `x̂_1 = 1/2` with `Δ = 3/10 > (ζ₀ / ζ₁) η c = 1/10`.
noncomputable def lowFixedStigmaParams : Params := ⟨3 / 10, 0, 1, 1, 1 / 4, 1 / 10, 1, 1⟩

/-- The stigma weights `σ_0 = 1/2` and `σ_1 = (1 + 3/2) / 2 = 5/4` of the figures. -/
example : stigmaWeight figureParams 0 = 1 / 2 ∧ stigmaWeight figureParams 1 = 5 / 4 := by
  rw [stigmaWeight_zero, stigmaWeight_one]
  norm_num [figureParams]

/-- The payoff matrix of the figures without the declaration: going out earns
`π_G(1) = -5/8` against going out and `π_G(0) = 3/4` against staying home. -/
example : payoffMatrix figureParams 0 = !![-5 / 8, 3 / 4; 1 / 20, 1 / 20] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [payoffMatrix, payoffOut, stigmaWeight, figureParams]

/-- The field of the figures at `x = 1/2`, without the declaration. -/
example : field figureParams 0 (1 / 2) = 1 / 320 := by
  rw [field_eq]
  norm_num [payoffOut, stigmaWeight, figureParams]

/-- The interior rest points of the figures: `x̂_0 = 28/55` and `x̂_1 = 26/95`. -/
example : restPoint figureParams 0 = 28 / 55 ∧ restPoint figureParams 1 = 26 / 95 := by
  refine ⟨?_, ?_⟩ <;> norm_num [restPoint, gain, stigmaWeight, figureParams]

/-- A constant forward solution at the rest point `x̂_0 = 28/55` of the figures; the constant
state `(28/55, 1 - 28/55)` is then a forward solution of the replicator dynamics of the game. -/
example : IsSolution figureParams 0 (fun _ => 28 / 55) ∧
    WantedExt.Biology.Ecology.BoundaryESSStabilityWanted.IsReplicatorSolution
      (payoffMatrix figureParams 0) fun _ => ![28 / 55, 1 - 28 / 55] := by
  have hsol : IsSolution figureParams 0 fun _ => 28 / 55 := by
    intro t _
    have h : field figureParams 0 (28 / 55) = 0 := by
      rw [field_eq]
      norm_num [payoffOut, stigmaWeight, figureParams]
    rw [h]
    exact hasDerivAt_const t _
  exact ⟨hsol, (isSolution_iff figureParams 0).1 hsol⟩

/-- The figures without the declaration: forward solutions exist from every share in `[0, 1]`
and stay there, `x̂_0 = 28/55` is asymptotically stable relative to `[0, 1]`, and `0` and `1`
are unstable relative to `[0, 1]`. -/
example : (∀ x₀ ∈ Icc (0 : ℝ) 1, ∃ p : ℝ → ℝ, p 0 = x₀ ∧ IsSolution figureParams 0 p) ∧
    (IsLyapunovStable (IsSolution figureParams 0) (28 / 55) (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution figureParams 0) (28 / 55)
        (Icc 0 1 ∩ Metric.ball (28 / 55) δ)) ∧
    ¬ IsLyapunovStable (IsSolution figureParams 0) 0 (Icc 0 1) ∧
    ¬ IsLyapunovStable (IsSolution figureParams 0) 1 (Icc 0 1) := by
  obtain ⟨-, hex, -, -, -, hlt, -⟩ := replicator_dynamics_of_self_restraint figureParams
  have hx : restPoint figureParams 0 = 28 / 55 := by
    norm_num [restPoint, gain, stigmaWeight, figureParams]
  have hB : stigmaWeight figureParams 0 * figureParams.ζ₁ < figureParams.η * figureParams.c := by
    norm_num [stigmaWeight, figureParams]
  have hstab := (hlt 0 hB).2 (by rw [hx]; norm_num)
  rw [hx] at hstab
  exact ⟨hex 0, hstab⟩

/-- The declaration lowers the interior rest point of the figures, as the criterion
`Δ = 19/20 < (ζ₀ / ζ₁) η c = 3` says. -/
example : restPoint figureParams 1 < restPoint figureParams 0 ∧
    gain figureParams < figureParams.ζ₀ / figureParams.ζ₁ * (figureParams.η * figureParams.c) := by
  obtain ⟨-, -, -, -, -, -, -, hdecl, -⟩ := replicator_dynamics_of_self_restraint figureParams
  have hint : ∀ ι, stigmaWeight figureParams ι * figureParams.ζ₁ <
      figureParams.η * figureParams.c ∧ restPoint figureParams ι ∈ Ioo 0 1 := by
    intro ι
    fin_cases ι <;>
      norm_num [restPoint, gain, stigmaWeight, figureParams]
  have hcrit : gain figureParams <
      figureParams.ζ₀ / figureParams.ζ₁ * (figureParams.η * figureParams.c) := by
    norm_num [gain, figureParams]
  have h := hdecl (by norm_num [figureParams]) (by norm_num [figureParams])
    (by norm_num [figureParams]) hint
  exact ⟨h.2 hcrit, hcrit⟩

/-- The bistable case: `x̂_0 = 1/2` is interior and unstable, and `0` and `1` are
asymptotically stable, relative to `[0, 1]`. -/
example : restPoint bistableParams 0 = 1 / 2 ∧
    ¬ IsLyapunovStable (IsSolution bistableParams 0) (1 / 2) (Icc 0 1) ∧
    (IsLyapunovStable (IsSolution bistableParams 0) 0 (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution bistableParams 0) 0
        (Icc 0 1 ∩ Metric.ball 0 δ)) ∧
    (IsLyapunovStable (IsSolution bistableParams 0) 1 (Icc 0 1) ∧
      ∃ δ > 0, IsGloballyAttracting (IsSolution bistableParams 0) 1
        (Icc 0 1 ∩ Metric.ball 1 δ)) := by
  obtain ⟨-, -, -, -, -, -, hgt, -⟩ := replicator_dynamics_of_self_restraint bistableParams
  have hx : restPoint bistableParams 0 = 1 / 2 := by
    norm_num [restPoint, gain, stigmaWeight, bistableParams]
  have hB : bistableParams.η * bistableParams.c <
      stigmaWeight bistableParams 0 * bistableParams.ζ₁ := by
    norm_num [stigmaWeight, bistableParams]
  have hstab := (hgt 0 hB).2 (by rw [hx]; norm_num)
  rw [hx] at hstab
  exact ⟨hx, hstab⟩

/-- In the bistable case, the interior condition `η c + σ (ζ₀ - ζ₁) < Δ < σ ζ₀` reads
`3/5 < 4/5 < 1`. -/
example : bistableParams.η * bistableParams.c + stigmaWeight bistableParams 0 *
      (bistableParams.ζ₀ - bistableParams.ζ₁) < gain bistableParams ∧
    gain bistableParams < stigmaWeight bistableParams 0 * bistableParams.ζ₀ := by
  norm_num [gain, stigmaWeight, bistableParams]

/-- The zeros of the field of the figures without the declaration are `0`, `1` and `28/55`. -/
example (x : ℝ) : field figureParams 0 x = 0 ↔ x = 0 ∨ x = 1 ∨ x = 28 / 55 := by
  obtain ⟨-, -, -, hzero, -⟩ := replicator_dynamics_of_self_restraint figureParams
  have hx : restPoint figureParams 0 = 28 / 55 := by
    norm_num [restPoint, gain, stigmaWeight, figureParams]
  rw [← hx]
  exact hzero 0 (by norm_num [stigmaWeight, figureParams]) x

/-- In the degenerate case `η c = σ ζ₁` with `Δ = σ ζ₀`, every share is a rest point. -/
example (x : ℝ) : field degenerateParams 0 x = 0 := by
  obtain ⟨-, -, -, -, hdeg, -⟩ := replicator_dynamics_of_self_restraint degenerateParams
  exact (hdeg 0 (by norm_num [stigmaWeight, degenerateParams]) x).2
    (Or.inr (Or.inr (by norm_num [gain, stigmaWeight, degenerateParams])))

/-- With `ζ₀ > ζ₁ > 0`, the criterion `Δ < (ζ₀ / ζ₁) η c` holds at every rest point
`x̂_ι ∈ (0, 1)` of the regime `η c > σ_ι ζ₁`. -/
example (P : Params) (ι : Fin 2) (hζ₁ : 0 < P.ζ₁) (hζ : P.ζ₁ < P.ζ₀)
    (hB : stigmaWeight P ι * P.ζ₁ < P.η * P.c) (hx : restPoint P ι ∈ Ioo 0 1) :
    gain P < P.ζ₀ / P.ζ₁ * (P.η * P.c) :=
  ((replicator_dynamics_of_self_restraint P).2.2.2.2.2.2.2.2.2 hζ₁ hζ).1 ι hB hx

/-- The source's form for the figures (`ζ₀ = 1/2 > ζ₁ = 1/4 > 0`, `σ, ρ > 0`): the declaration
lowers the interior rest point, and the derivatives of `x̂_0` in `σ` and of `x̂_1` in `ρ` are
negative. -/
example : restPoint figureParams 1 < restPoint figureParams 0 ∧
    (∃ d, HasDerivAt (fun v => restPoint { figureParams with σ := v } 0) d figureParams.σ ∧
      d < 0) ∧
    ∃ d, HasDerivAt (fun v => restPoint { figureParams with ρ := v } 1) d figureParams.ρ ∧
      d < 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsrc⟩ := replicator_dynamics_of_self_restraint figureParams
  have hint : ∀ ι, stigmaWeight figureParams ι * figureParams.ζ₁ <
      figureParams.η * figureParams.c ∧ restPoint figureParams ι ∈ Ioo 0 1 := by
    intro ι
    fin_cases ι <;>
      norm_num [restPoint, gain, stigmaWeight, figureParams]
  obtain ⟨-, hpos⟩ := hsrc (by norm_num [figureParams]) (by norm_num [figureParams])
  obtain ⟨hdecl, hderiv⟩ := hpos (by norm_num [figureParams]) (by norm_num [figureParams])
  exact ⟨hdecl hint, (hderiv 0 (hint 0).1 (hint 0).2).1, (hderiv 1 (hint 1).1 (hint 1).2).2 rfl⟩

/-- Outside the interior regime the criterion can fail, and then the declaration raises the
rest point: here `Δ = 3 > (ζ₀ / ζ₁) η c = 2`, `x̂_0 = 22/7 ∉ (0, 1)` and `x̂_1 = 10/3`. -/
example : restPoint largeGainParams 0 = 22 / 7 ∧ restPoint largeGainParams 1 = 10 / 3 ∧
    restPoint largeGainParams 0 < restPoint largeGainParams 1 ∧
    ¬ gain largeGainParams <
      largeGainParams.ζ₀ / largeGainParams.ζ₁ * (largeGainParams.η * largeGainParams.c) := by
  have h0 : restPoint largeGainParams 0 = 22 / 7 := by
    norm_num [restPoint, gain, stigmaWeight, largeGainParams]
  have h1 : restPoint largeGainParams 1 = 10 / 3 := by
    norm_num [restPoint, gain, stigmaWeight, largeGainParams]
  have hiff := restPoint_one_lt_restPoint_zero_iff largeGainParams
    (by norm_num [largeGainParams]) (by norm_num [largeGainParams])
    (by norm_num [largeGainParams]) (by norm_num [stigmaWeight, largeGainParams])
  refine ⟨h0, h1, by rw [h0, h1]; norm_num, fun hcrit => ?_⟩
  have := hiff.2 hcrit
  rw [h0, h1] at this
  norm_num at this

/-- Items 6 and 7 do not assume `ζ₀ > ζ₁`, and without it their other case occurs: for
`ζ₀ = 1/10 < ζ₁ = 1`, both regimes have interior stable rest points, `x̂_0 = 11/30` and
`x̂_1 = 1/2`, the declaration raises the share, and the derivatives of `x̂_0` in `σ` and of `x̂_1`
in `ρ` are positive, as `Δ = 3/10 > (ζ₀ / ζ₁) η c = 1/10`. Item 8, which assumes `ζ₀ > ζ₁`, does
not apply. -/
example : restPoint lowFixedStigmaParams 0 = 11 / 30 ∧ restPoint lowFixedStigmaParams 1 = 1 / 2 ∧
    restPoint lowFixedStigmaParams 0 < restPoint lowFixedStigmaParams 1 ∧
    (∃ d, HasDerivAt (fun v => restPoint { lowFixedStigmaParams with σ := v } 0) d
      lowFixedStigmaParams.σ ∧ 0 < d) ∧
    ∃ d, HasDerivAt (fun v => restPoint { lowFixedStigmaParams with ρ := v } 1) d
      lowFixedStigmaParams.ρ ∧ 0 < d := by
  obtain ⟨-, -, -, -, -, -, -, hdecl, hcs, -⟩ :=
    replicator_dynamics_of_self_restraint lowFixedStigmaParams
  have h0 : restPoint lowFixedStigmaParams 0 = 11 / 30 := by
    norm_num [restPoint, gain, stigmaWeight, lowFixedStigmaParams]
  have h1 : restPoint lowFixedStigmaParams 1 = 1 / 2 := by
    norm_num [restPoint, gain, stigmaWeight, lowFixedStigmaParams]
  have hint : ∀ ι, stigmaWeight lowFixedStigmaParams ι * lowFixedStigmaParams.ζ₁ <
      lowFixedStigmaParams.η * lowFixedStigmaParams.c ∧
      restPoint lowFixedStigmaParams ι ∈ Ioo 0 1 := by
    intro ι
    fin_cases ι <;>
      norm_num [restPoint, gain, stigmaWeight, lowFixedStigmaParams]
  have hcrit : lowFixedStigmaParams.ζ₀ / lowFixedStigmaParams.ζ₁ *
      (lowFixedStigmaParams.η * lowFixedStigmaParams.c) < gain lowFixedStigmaParams := by
    norm_num [gain, lowFixedStigmaParams]
  -- Item 6 agrees: the declaration does not lower the share, as the criterion fails.
  have hnot : ¬ restPoint lowFixedStigmaParams 1 < restPoint lowFixedStigmaParams 0 := fun hlt =>
    (not_lt.2 hcrit.le) ((hdecl (by norm_num [lowFixedStigmaParams])
      (by norm_num [lowFixedStigmaParams]) (by norm_num [lowFixedStigmaParams]) hint).1 hlt)
  obtain ⟨-, -, -, -, -, -, ⟨d, hd, -, -, hσpos⟩, -⟩ := hcs (by norm_num [lowFixedStigmaParams])
    (by norm_num [lowFixedStigmaParams]) (by norm_num [lowFixedStigmaParams])
    (by norm_num [lowFixedStigmaParams]) (by norm_num [lowFixedStigmaParams]) 0 (hint 0).1
    (hint 0).2
  obtain ⟨-, -, -, -, -, -, -, hρ⟩ := hcs (by norm_num [lowFixedStigmaParams])
    (by norm_num [lowFixedStigmaParams]) (by norm_num [lowFixedStigmaParams])
    (by norm_num [lowFixedStigmaParams]) (by norm_num [lowFixedStigmaParams]) 1 (hint 1).1
    (hint 1).2
  obtain ⟨d', hd', -, -, hρpos⟩ := hρ rfl
  refine ⟨h0, h1, ?_, ⟨d, hd, hσpos hcrit⟩, ⟨d', hd', hρpos hcrit⟩⟩
  rcases lt_or_eq_of_le (not_lt.1 hnot) with h | h
  · exact h
  · rw [h0, h1] at h
    norm_num at h

/-- The comparative statics of the figures without the declaration: the derivative of `x̂_0` in
`u_out` is `1 / (η c - σ ζ₁) = 8/11`, and its derivative in `σ` is negative. -/
example : HasDerivAt (fun v => restPoint { figureParams with uOut := v } 0) (8 / 11)
      figureParams.uOut ∧
    ∃ d, HasDerivAt (fun v => restPoint { figureParams with σ := v } 0) d figureParams.σ ∧
      d < 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hcs, -⟩ := replicator_dynamics_of_self_restraint figureParams
  have hB : stigmaWeight figureParams 0 * figureParams.ζ₁ < figureParams.η * figureParams.c := by
    norm_num [stigmaWeight, figureParams]
  have hx : restPoint figureParams 0 ∈ Ioo 0 1 := by
    norm_num [restPoint, gain, stigmaWeight, figureParams]
  obtain ⟨-, -, -, -, -, -, ⟨d, hd, -, hneg, -⟩, -⟩ := hcs (by norm_num [figureParams])
    (by norm_num [figureParams]) (by norm_num [figureParams]) (by norm_num [figureParams])
    (by norm_num [figureParams]) 0 hB hx
  refine ⟨?_, d, hd, hneg (by norm_num [gain, figureParams])⟩
  convert hasDerivAt_restPoint_uOut figureParams 0 using 1
  norm_num [stigmaWeight, figureParams]

/-- Under the declaration, the derivative of `x̂_1` in `ρ` for the figures is negative. -/
example : ∃ d, HasDerivAt (fun v => restPoint { figureParams with ρ := v } 1) d
      figureParams.ρ ∧ d < 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hcs, -⟩ := replicator_dynamics_of_self_restraint figureParams
  have hB : stigmaWeight figureParams 1 * figureParams.ζ₁ < figureParams.η * figureParams.c := by
    norm_num [stigmaWeight, figureParams]
  have hx : restPoint figureParams 1 ∈ Ioo 0 1 := by
    norm_num [restPoint, gain, stigmaWeight, figureParams]
  obtain ⟨-, -, -, -, -, -, -, hρ⟩ := hcs (by norm_num [figureParams])
    (by norm_num [figureParams]) (by norm_num [figureParams]) (by norm_num [figureParams])
    (by norm_num [figureParams]) 1 hB hx
  obtain ⟨d, hd, -, hneg, -⟩ := hρ rfl
  exact ⟨d, hd, hneg (by norm_num [gain, figureParams])⟩

end DomainsTest.Biology.Epidemiology.SelfRestraintReplicator
