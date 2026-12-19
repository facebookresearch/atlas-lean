/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DynamicVaccineSupplyESS

/-!
# Tests for evolutionarily stable vaccination limits under dynamic vaccine availability

Witnesses for every regime of `esss_classification`, with `M = 1` influencer and `k = 0` unless
stated otherwise:

* the rates `λ = 2`, `r = b = ν_b = 1`, `d = ν_e = 0` give `ρ = 1`, and with the costs below the
  non-vaccinating response is a self-eradicating ESSS (item 1 at `ρ = 1`);
* the rates `λ = r = b = ν_b = 1`, `d = ν_e = 0` give `ρ = 1/2 < 1`; with
  `c_{v_1} = c_{v_2} = c̄_{v_2} = 1`, `c_i = 0` and `c_f = 0`, `h(0, 0) = 2 > 0`, and the
  non-vaccinating response is a self-eradicating ESSS (item 1); with `c_{v_1} = 0`, `c_f = 1` and
  `k = 1`, `h(0, 0) = -1 < 0`, and no response is an ESSS with `q* = 0` at `(0, 0)`;
* the rates `λ = 4`, `r = d = 0`, `b = 1`, `ν_b = 3`, `ν_e = 1` give `ρ = 4`, `θ*_nv = 3/4` and
  `b ρ - ν_b / θ*_nv = 0 < ν_e`; with `c_{v_1} = 0`, `c_{v_2} = 1`, `c̄_{v_2} = 10`, `c_i = 2` and
  `c_f = 5`, `h_i = 4 > 0` and `h_v < 0`, so a non-vaccinating and an eradicating ESSS coexist
  (items 2 and 3); with `c̄_{v_2} = 1` instead, `h_i = -5` and complete eradication holds
  (item 7); with `c_{v_1} = 1/2`, `c̄_{v_2} = 1` and `c_f(k) = k`, the hypotheses of item 8 hold,
  and complete eradication holds for `k = 1` but not for `k = 0`; with `c_i = 0` instead, item 8
  still gives strictly antitone `h_i`, and `h_i(M) = h_v(M)`;
* the rates `λ = 4`, `r = d = ν_e = 0`, `b = ν_b = 1` give `ρ = 4`, `θ*_nv = 3/4`,
  `b ρ - ν_b / θ*_nv = 8/3 > ν_e`, `ψ*_e = 1/2`, `ψ*_o = 1/4` and `θ*_o = 1/2`; with the costs of
  the coexisting case, `h_i = 7/2 > 0` and `h^o_v = -7/3 < 0`, so a non-vaccinating and a
  co-occurring ESSS coexist (items 2 and 4); with `c_{v_1} = 15/2`, `c_{v_2} = c̄_{v_2} = 1`,
  `c_i = 12` and `c_f = 0`, `h_i = -1/2` and `h^o_v = 1/2`, and no response is an ESSS (item 5).
-/

open Set

namespace DomainsTest.Biology.Epidemiology.DynamicVaccineSupplyESS

open Domains.Biology.Epidemiology
open Domains.Biology.Epidemiology.DynamicVaccineSupplyESS
open Domains.Biology.Epidemiology.PrematureVaccineESS (IsAttractorOf IsESSASOf affineBestResponses
  IsAttractor IsESSAS)

/-! ### The shared notions of `PrematureVaccineESS` -/

-- `IsAttractor` and `IsESSAS` of the premature-vaccine game are the shared notions at its field
-- and best responses.
example (P : PrematureVaccineESS.Params) (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    IsAttractor P q x ↔ IsAttractorOf (PrematureVaccineESS.field P q) x := Iff.rfl

example (P : PrematureVaccineESS.Params) (C : PrematureVaccineESS.Costs) (q : ℝ → ℝ → ℝ)
    (x : Fin 3 → ℝ) :
    IsESSAS P C q x ↔
      IsESSASOf (PrematureVaccineESS.field P) (PrematureVaccineESS.bestResponses P C) q x :=
  Iff.rfl

-- The minimizers of `q ↦ q h + c` over `[0, 1]`: `{0}` for `h = 1`, `{1}` for `h = -1`, and all of
-- `[0, 1]` for `h = 0`.
example : affineBestResponses 1 7 = {0} :=
  PrematureVaccineESS.affineBestResponses_eq_zero one_pos

example : affineBestResponses (-1) 7 = {1} :=
  PrematureVaccineESS.affineBestResponses_eq_one (by norm_num)

example : affineBestResponses 0 7 = Icc 0 1 := by
  ext q
  simp [affineBestResponses, isMinOn_iff]

/-! ### Parameters -/

-- The rates `λ = r = b = ν_b = 1`, `d = ν_e = 0`.
noncomputable def P₀ : Params := ⟨1, 1, 1, 0, 1, 0⟩

-- The rates `λ = 2`, `r = b = ν_b = 1`, `d = ν_e = 0`, for which `ρ = 1`.
noncomputable def P₃ : Params := ⟨2, 1, 1, 0, 1, 0⟩

-- The rates `λ = 4`, `r = d = 0`, `b = 1`, `ν_b = 3`, `ν_e = 1`.
noncomputable def P₁ : Params := ⟨4, 0, 1, 0, 3, 1⟩

-- The rates `λ = 4`, `r = d = ν_e = 0`, `b = ν_b = 1`.
noncomputable def P₂ : Params := ⟨4, 0, 1, 0, 1, 0⟩

-- The costs `c_{v_1} = c_{v_2} = c̄_{v_2} = 1`, `c_i = 0`, `c_f = 0`, `M = 1`.
noncomputable def C₀ : Costs := ⟨1, 1, 1, 0, fun _ => 0, 1⟩

-- The costs `c_{v_1} = 0`, `c_{v_2} = 1`, `c̄_{v_2} = 10`, `c_i = 2`, `c_f = 5`, `M = 1`.
noncomputable def C₁ : Costs := ⟨0, 1, 10, 2, fun _ => 5, 1⟩

-- The costs `c_{v_1} = 0`, `c_{v_2} = c̄_{v_2} = 1`, `c_i = 2`, `c_f = 5`, `M = 1`.
noncomputable def C₂ : Costs := ⟨0, 1, 1, 2, fun _ => 5, 1⟩

-- The costs `c_{v_1} = 15/2`, `c_{v_2} = c̄_{v_2} = 1`, `c_i = 12`, `c_f = 0`, `M = 1`.
noncomputable def C₃ : Costs := ⟨15 / 2, 1, 1, 12, fun _ => 0, 1⟩

-- The costs `c_{v_1} = 1/2`, `c_{v_2} = c̄_{v_2} = 1`, `c_i = 2`, `c_f(k) = k`, `M = 1`.
noncomputable def C₄ : Costs := ⟨1 / 2, 1, 1, 2, fun k => k, 1⟩

/-! ### The model's notation -/

example : rho P₀ = 1 / 2 := by norm_num [rho, P₀]

example : rho P₁ = 4 := by norm_num [rho, P₁]

example : rho P₂ = 4 := by norm_num [rho, P₂]

example (ψ : ℝ) : avail P₁ ψ = 3 + ψ := by simp [avail, P₁]

example : rate P₁ 0 0 = 4 := by norm_num [rate, avail, P₁]

example (θ ψ : ℝ) :
    rate P₁ θ ψ = 1 + 4 * θ * (1 - θ - ψ) + (3 + ψ) * (1 - θ - ψ) := by
  simp [rate, avail, P₁]

-- The disease-free state `(0, 0, 1/4)` is an equilibrium of the non-vaccinating response for `P₁`.
example : field P₁ (fun _ _ => 0) ![0, 0, 1 / 4] = 0 := by
  funext i
  fin_cases i <;> norm_num [field, rate, avail, rho, P₁]

example : infectionProb P₁ (3 / 4) 0 = 1 / 2 := by norm_num [infectionProb, avail, P₁]

example : infectionProb P₂ (1 / 2) (1 / 4) = 2 / 3 := by norm_num [infectionProb, avail, P₂]

example : toPrematureCosts C₁ = ⟨0, 1, 10, 2, 0⟩ := rfl

example : thetaNV P₁ = 3 / 4 := by norm_num [thetaNV, rho, P₁]

example : threshold P₁ = 0 := by norm_num [threshold, thetaNV, rho, P₁]

example : threshold P₂ = 8 / 3 := by norm_num [threshold, thetaNV, rho, P₂]

-- For `ν_e = 0`, `ψ*_e = ν_b / (b + ν_b)`.
example : psiE P₂ = 1 / 2 := by norm_num [psiE, P₂]

example : psiO P₂ = 1 / 4 := by norm_num [psiO, rho, P₂]

example : thetaO P₂ = 1 / 2 := by norm_num [thetaO, psiO, thetaNV, rho, P₂]

example : psiEc (P := P₁) 0 = 0 := psiEc_zero

example : psiOc (P := P₂) 1 = 1 / 4 := by norm_num [psiOc, rho, P₂]

example : freeState (P := P₁) 0 = ![0, 0, 1 / 4] := by
  funext i
  fin_cases i <;> norm_num [freeState, psiEc_zero, rate, avail, P₁]

example : endemicState (P := P₂) 1 0 = 1 / 2 ∧ endemicState (P := P₂) 1 1 = 1 / 4 := by
  norm_num [endemicState, psiOc, thetaNV, rho, P₂]

example : ((1 / 2 : ℝ), (1 / 4 : ℝ)) ∈ triangle := by norm_num [triangle]

example : ((1 : ℝ), (1 : ℝ)) ∉ triangle := by norm_num [triangle]

example : fc 4 0 (1 / 8) = 1 / 2 := by norm_num [PrematureVaccineESS.response]

example : fc 4 0 1 = 1 := by norm_num [PrematureVaccineESS.response]

/-! ### Net costs of vaccinating -/

-- `h(0, 0) = 2` for `P₀`, `C₀`.
example : incentive P₀ C₀ 0 0 0 = 2 := by
  norm_num [incentive, infectionProb, avail, PrematureVaccineESS.sideEffectCost, toPrematureCosts,
    P₀, C₀]

-- `h_i = 10 - 1/2 · 2 - 5 = 4` for `P₁`, `C₁`.
theorem hI_P₁_C₁ : hI P₁ C₁ 0 = 4 := by
  norm_num [hI, incentive, thetaNV, rho, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
    toPrematureCosts, P₁, C₁]

-- `h_i = 1 - 1/2 · 2 - 5 = -5` for `P₁`, `C₂`.
theorem hI_P₁_C₂ : hI P₁ C₂ 0 = -5 := by
  norm_num [hI, incentive, thetaNV, rho, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
    toPrematureCosts, P₁, C₂]

-- `θ*_nv = 3/4 < ψ*_e` for `P₁`.
theorem psiE_P₁ : 3 / 4 < psiE P₁ := by
  have h := ((threshold_iff (P := P₁) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [rho, P₁])).1).1 (by norm_num [threshold, thetaNV, rho, P₁])
  have : thetaNV P₁ = 3 / 4 := by norm_num [thetaNV, rho, P₁]
  linarith

-- For `P₁`, the side-effect cost at `ψ*_e` is at most `c_{v_2} / ψ*_e < 4/3`.
theorem sideEffect_P₁ (C : Costs) (hcv2 : C.cv2 = 1) :
    PrematureVaccineESS.sideEffectCost (toPrematureCosts C) (psiE P₁) < 4 / 3 := by
  have hψ := psiE_P₁
  have hne : psiE P₁ ≠ 0 := by linarith
  simp only [PrematureVaccineESS.sideEffectCost, hne, ↓reduceIte, toPrematureCosts, hcv2]
  refine (min_le_right _ _).trans_lt ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

-- `h_v < 0` for `P₁` and the costs `C₁` and `C₂` (`h_v ≤ 4/3 - 5`).
theorem hV_P₁_C₁ : hV P₁ C₁ 0 < 0 := by
  have := sideEffect_P₁ C₁ rfl
  simp only [hV, incentive, infectionProb, mul_zero, zero_div, zero_mul, sub_zero]
  norm_num [C₁] at this ⊢
  linarith

theorem hV_P₁_C₂ : hV P₁ C₂ 0 < 0 := by
  have := sideEffect_P₁ C₂ rfl
  simp only [hV, incentive, infectionProb, mul_zero, zero_div, zero_mul, sub_zero]
  norm_num [C₂] at this ⊢
  linarith

-- `h_i = 10 - 3/4 · 2 - 5 = 7/2` and `h^o_v = 4 - 2/3 · 2 - 5 = -7/3` for `P₂`, `C₁`.
theorem hI_P₂_C₁ : hI P₂ C₁ 0 = 7 / 2 := by
  norm_num [hI, incentive, thetaNV, rho, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
    toPrematureCosts, P₂, C₁]

theorem hVo_P₂_C₁ : hVo P₂ C₁ 0 = -7 / 3 := by
  norm_num [hVo, incentive, thetaO, psiO, thetaNV, rho, infectionProb, avail,
    PrematureVaccineESS.sideEffectCost, toPrematureCosts, P₂, C₁]

-- `h_i = 17/2 - 3/4 · 12 = -1/2` and `h^o_v = 17/2 - 2/3 · 12 = 1/2` for `P₂`, `C₃`.
theorem hI_P₂_C₃ : hI P₂ C₃ 0 = -1 / 2 := by
  norm_num [hI, incentive, thetaNV, rho, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
    toPrematureCosts, P₂, C₃]

theorem hVo_P₂_C₃ : hVo P₂ C₃ 0 = 1 / 2 := by
  norm_num [hVo, incentive, thetaO, psiO, thetaNV, rho, infectionProb, avail,
    PrematureVaccineESS.sideEffectCost, toPrematureCosts, P₂, C₃]

-- The utility is affine in `q` with slope `h`, and a positive `h` makes `0` the unique best
-- response.
example (q : ℝ) :
    utility P₁ C₁ 0 q (thetaNV P₁) 0 = q * 4 + (infectionProb P₁ (thetaNV P₁) 0 * 2 + 5) := by
  simp only [utility]
  rw [show incentive P₁ C₁ 0 (thetaNV P₁) 0 = 4 from hI_P₁_C₁]
  rfl

example : bestResponses P₁ C₁ 0 (thetaNV P₁) 0 = {0} :=
  bestResponses_eq_zero (by rw [← hI, hI_P₁_C₁]; norm_num)

/-! ### The regimes of the classification -/

-- Item 1: for `P₀`, `C₀`, the non-vaccinating response is a self-eradicating ESSS.
example : ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = 0 ∧ IsESSS P₀ C₀ 0 (fc 0) x ∧ fc 0 (x 0) (x 1) = 0 :=
  (esss_classification P₀ C₀ (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀])
    (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [C₀])
    (by norm_num [C₀])).1 0 (by norm_num [rho, P₀])
    (by norm_num [incentive, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
      toPrematureCosts, P₀, C₀])

-- Without `h(0, 0) > 0`, item 1 fails: for `P₀`, `M = k = 1`, `c_{v_1} = 0` and `c_f = 1`,
-- `h(0, 0) = -1 < 0`, so no response is an ESSS with `q* = 0` at a state with fractions `(0, 0)`.
noncomputable def C₅ : Costs := ⟨0, 1, 1, 0, fun _ => 1, 1⟩

example (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) (hq : q 0 0 = 0) :
    ¬ IsESSS P₀ C₅ 1 q x := by
  rintro ⟨-, hbest, -⟩
  rw [hx0, hx1, hq] at hbest
  have hneg : incentive P₀ C₅ 1 0 0 < 0 := by
    norm_num [incentive, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
      toPrematureCosts, P₀, C₅]
  rw [bestResponses_eq_one hneg] at hbest
  exact one_ne_zero (Set.singleton_eq_singleton_iff.1 hbest)

-- Item 1 at `ρ = 1`: for `P₃`, `C₀`, the non-vaccinating response is a self-eradicating ESSS.
example : ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = 0 ∧ IsESSS P₃ C₀ 0 (fc 0) x ∧ fc 0 (x 0) (x 1) = 0 :=
  (esss_classification P₃ C₀ (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃])
    (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [C₀])
    (by norm_num [C₀])).1 0 (by norm_num [rho, P₃])
    (by norm_num [incentive, infectionProb, avail, PrematureVaccineESS.sideEffectCost,
      toPrematureCosts, P₃, C₀])

-- At `ρ = 1` the disease-free state `(0, 0, 1/2)` is an attractor of the non-vaccinating response.
example : IsAttractorOf (field P₃ (fun _ _ => 0)) ![0, 0, etaStar P₃] :=
  isAttractorOf_zero_of_rho_eq_one (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃])
    (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [rho, P₃])

example : etaStar P₃ = 1 / 2 := by norm_num [etaStar, P₃]

-- Items 2 and 3: for `P₁`, `C₁`, a non-vaccinating and an eradicating ESSS coexist.
example : (∃ x : Fin 3 → ℝ, x 0 = thetaNV P₁ ∧ x 1 = 0 ∧ IsESSS P₁ C₁ 0 (fc 0) x) ∧
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = 0 ∧ x 1 = psiE P₁ ∧ IsESSS P₁ C₁ 0 (fc β) x := by
  have h := (esss_classification P₁ C₁ (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [C₁]) (by norm_num [C₁])).2.1 (by norm_num [rho, P₁])
  obtain ⟨x, hx0, hx1, hx, -⟩ := h.1 0 (by rw [hI_P₁_C₁]; norm_num)
  obtain ⟨β, hβ, y, hy0, hy1, hy, -⟩ :=
    h.2.1 0 hV_P₁_C₁ (by norm_num [threshold, thetaNV, rho, P₁])
  exact ⟨⟨x, hx0, hx1, hx⟩, β, hβ, y, hy0, hy1, hy⟩

-- Items 2 and 4: for `P₂`, `C₁`, a non-vaccinating and a co-occurring ESSS coexist.
example : (∃ x : Fin 3 → ℝ, x 0 = thetaNV P₂ ∧ x 1 = 0 ∧ IsESSS P₂ C₁ 0 (fc 0) x) ∧
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = thetaO P₂ ∧ x 1 = psiO P₂ ∧ IsESSS P₂ C₁ 0 (fc β) x := by
  have h := (esss_classification P₂ C₁ (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [C₁]) (by norm_num [C₁])).2.1 (by norm_num [rho, P₂])
  obtain ⟨x, hx0, hx1, hx, -⟩ := h.1 0 (by rw [hI_P₂_C₁]; norm_num)
  obtain ⟨β, hβ, y, hy0, hy1, hy, -⟩ :=
    h.2.2.1 0 (by rw [hVo_P₂_C₁]; norm_num) (by norm_num [threshold, thetaNV, rho, P₂])
  exact ⟨⟨x, hx0, hx1, hx⟩, β, hβ, y, hy0, hy1, hy⟩

-- Item 5: for `P₂`, `C₃`, no response `π(β)` with `β ≥ 0` is an ESSS.
example : ∀ β, 0 ≤ β → ∀ x, ¬ IsESSS P₂ C₃ 0 (fc β) x := by
  have h := (esss_classification P₂ C₃ (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [C₃]) (by norm_num [C₃])).2.1 (by norm_num [rho, P₂])
  have hT : threshold P₂ = 8 / 3 := by norm_num [threshold, thetaNV, rho, P₂]
  have hνe : P₂.νe = 0 := rfl
  have h1 : P₂.νe ≠ threshold P₂ := by rw [hT, hνe]; norm_num
  have h2 : hI P₂ C₃ 0 ≤ 0 := by rw [hI_P₂_C₃]; norm_num
  have h3 : ¬ (hV P₂ C₃ 0 < 0 ∧ threshold P₂ < P₂.νe) := by
    rintro ⟨-, h'⟩
    rw [hT, hνe] at h'
    norm_num at h'
  have h4 : ¬ (hVo P₂ C₃ 0 < 0 ∧ P₂.νe < threshold P₂) := by
    rintro ⟨h', -⟩
    rw [hVo_P₂_C₃] at h'
    norm_num at h'
  exact h.2.2.2.1 0 h1 h2 h3 h4

-- Item 7: for `P₁`, `C₂`, complete eradication holds.
example : CompleteEradication P₁ C₂ 0 := by
  have h := (esss_classification P₁ C₂ (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [C₂]) (by norm_num [C₂])).2.1 (by norm_num [rho, P₁])
  have hT : threshold P₁ = 0 := by norm_num [threshold, thetaNV, rho, P₁]
  have hνe : P₁.νe = 1 := rfl
  exact (h.2.2.2.2.2.1 0 (by rw [hT, hνe]; norm_num)).2
    ⟨by rw [hI_P₁_C₂]; norm_num, hV_P₁_C₂, by rw [hT, hνe]; norm_num⟩

-- Item 8: for `P₁`, `C₄`, the hypotheses of the threshold hold, and complete eradication holds
-- for `k = 1` but not for `k = 0`.
example : CompleteEradication P₁ C₄ 1 ∧ ¬ CompleteEradication P₁ C₄ 0 := by
  have h := (esss_classification P₁ C₄ (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [C₄]) (by norm_num [C₄])).2.1 (by norm_num [rho, P₁])
  have hT : threshold P₁ = 0 := by norm_num [threshold, thetaNV, rho, P₁]
  have hνe : P₁.νe = 1 := rfl
  obtain ⟨-, -, -, -, -, kbar, hkM, ⟨hv, hi⟩, -, hCE⟩ :=
    h.2.2.2.2.2.2 (by rw [hT, hνe]; norm_num) (by norm_num [C₄]) (by norm_num [C₄])
      (by norm_num [C₄]) (fun a b hab => by simpa [C₄] using hab)
  -- `h_v(0) > 0`, so `k̄ ≠ 0`
  have hv0 : 0 < hV P₁ C₄ 0 := by
    have hψ := psiE_P₁
    have hS := PrematureVaccineESS.sideEffectCost_pos (C := toPrematureCosts C₄)
      (by norm_num [toPrematureCosts, C₄]) (by norm_num [toPrematureCosts, C₄])
      (show (0 : ℝ) ≤ psiE P₁ by linarith)
    simp only [hV, incentive, infectionProb, mul_zero, zero_div, zero_mul, sub_zero]
    norm_num [C₄] at hS ⊢
    linarith
  have hkM' : kbar ≤ 1 := hkM
  have hk : kbar = 1 := by
    interval_cases kbar
    · linarith
    · rfl
  exact ⟨(hCE 1).2 (by rw [hk]), fun h0 => by have := (hCE 0).1 h0; rw [hk] at this; omega⟩

-- The costs `c_{v_1} = 1/2`, `c_{v_2} = c̄_{v_2} = 1`, `c_i = 0`, `c_f(k) = k`, `M = 1`.
noncomputable def C₆ : Costs := ⟨1 / 2, 1, 1, 0, fun k => k, 1⟩

-- Item 8 also applies with `c_i = 0`: for `P₁` and `C₆`, `h_i` is strictly antitone in `k`, and
-- `h_i(M) = h_v(M)`, so the strict inequality `h_i(M) < h_v(M)` needs `c_i > 0`.
example : StrictAnti (hI P₁ C₆) ∧ hI P₁ C₆ 1 = hV P₁ C₆ 1 := by
  have h := (esss_classification P₁ C₆ (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [C₆]) (by norm_num [C₆])).2.1 (by norm_num [rho, P₁])
  have hT : threshold P₁ = 0 := by norm_num [threshold, thetaNV, rho, P₁]
  have hνe : P₁.νe = 1 := rfl
  obtain ⟨hs, -⟩ := h.2.2.2.2.2.2 (by rw [hT, hνe]; norm_num) (by norm_num [C₆])
    (by norm_num [C₆]) (by norm_num [C₆]) (fun a b hab => by simpa [C₆] using hab)
  exact ⟨hs, by simp [hI, hV, incentive, C₆]⟩

-- Item 9: the stating theorem itself gives rates and costs for which a non-vaccinating ESSS
-- coexists with an eradicating one, and others for which it coexists with a co-occurring one.
example : ∃ (P : Params) (C : Costs) (k : ℕ), 1 < rho P ∧
    (∃ x : Fin 3 → ℝ, x 0 = thetaNV P ∧ x 1 = 0 ∧ IsESSS P C k (fc 0) x) ∧
    ∃ β, 0 ≤ β ∧ ∃ x : Fin 3 → ℝ, x 0 = thetaO P ∧ x 1 = psiO P ∧ IsESSS P C k (fc β) x := by
  obtain ⟨P, C, k, -, hρ, ⟨x, hx0, hx1, hx, -⟩, β, hβ, y, hy0, hy1, hy, -⟩ :=
    (esss_classification P₁ C₁ (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
      (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [C₁])
      (by norm_num [C₁])).2.2.2
  exact ⟨P, C, k, hρ, ⟨x, hx0, hx1, hx⟩, β, hβ, y, hy0, hy1, hy⟩

end DomainsTest.Biology.Epidemiology.DynamicVaccineSupplyESS
