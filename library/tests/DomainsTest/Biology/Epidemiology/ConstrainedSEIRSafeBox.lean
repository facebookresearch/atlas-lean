/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConstrainedSEIRSafeBox
public import DomainsTest.Biology.Epidemiology.ConstrainedSEIRControl

/-!
# Tests for the safe box of the constrained SEIR model

Two uses of `box_robustly_invariant`. With the parameters `p0` (`γ_nom / β_nom = 1/5`,
`γ_nom I_max / η = 3/80`, `I_max = 3/20`), its hypotheses are met by a trajectory from the corner
`(1/5, 3/80, 3/20)` of the box, where `S`, `E` and `I` all take their largest allowed values. From a
disease-free state of the box, where `‖(E(0), I(0))‖ = 0`, its decay bound gives `E = I = 0`.
-/

open Real
open Domains.Biology.Epidemiology.ConstrainedSEIRControl
open DomainsTest.Biology.Epidemiology.ConstrainedSEIRControl (p0 p0_valid)

/-- Some admissible input has a trajectory from the corner of the box, and it decays. -/
example : ∃ β γ S E I : ℝ → ℝ, IsAdmissible p0 β γ ∧ IsSolution p0 β γ S E I ∧
    (S 0, E 0, I 0) = (1 / 5, 3 / 80, 3 / 20) ∧ (∀ t, 0 ≤ t → I t ≤ 3 / 20) ∧
      ∃ Γ κ : ℝ, 0 < Γ ∧ 0 < κ ∧
        ∀ t, 0 ≤ t → ‖!₂[E t, I t]‖ ≤ Γ * exp (-κ * t) * ‖!₂[(3 / 80 : ℝ), 3 / 20]‖ := by
  have hx : ((1 / 5 : ℝ), (3 / 80 : ℝ), (3 / 20 : ℝ)) ∈ box p0 := by norm_num [box, stateSet, p0]
  obtain ⟨hsub, hrobust⟩ := box_robustly_invariant p0_valid
  obtain ⟨-, β, γ, S, E, I, hu, h, h0, -⟩ := hsub hx
  obtain ⟨-, hcap, hdecay, -⟩ := hrobust hu h (h0 ▸ hx)
  obtain ⟨-, hE, hI⟩ : S 0 = 1 / 5 ∧ E 0 = 3 / 80 ∧ I 0 = 3 / 20 := by simpa using h0
  rw [hE, hI] at hdecay
  exact ⟨β, γ, S, E, I, hu, h, h0, fun t ht => by simpa [p0] using hcap t ht, hdecay⟩

/-- From a disease-free state of the box, `E` and `I` stay zero under every admissible input. -/
example {p : Params} (hp : p.Valid) {β γ S E I : ℝ → ℝ} (hu : IsAdmissible p β γ)
    (h : IsSolution p β γ S E I) (hx : (S 0, E 0, I 0) ∈ box p) (hE : E 0 = 0) (hI : I 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : E t = 0 ∧ I t = 0 := by
  obtain ⟨-, -, ⟨Γ, κ, -, -, hdecay⟩, -⟩ := (box_robustly_invariant hp).2 hu h hx
  have h0 : !₂[E 0, I 0] = 0 := by ext i; fin_cases i <;> simp [hE, hI]
  have ht0 : !₂[E t, I t] = 0 := by simpa [h0] using hdecay t ht
  exact ⟨by simpa using congr($ht0 0), by simpa using congr($ht0 1)⟩
