/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BlackSigatokaBackwardBifurcation
import Mathlib.Tactic.NormNum

/-!
# Black Sigatoka reproduction number and disease-free equilibrium tests
-/

namespace DomainsTest.Biology.Epidemiology.BlackSigatokaBackwardBifurcation

open scoped Matrix

open WantedExt.Biology.BlackSigatokaBackwardBifurcationWanted

/-- A point that is not an equilibrium cannot be attractive, even if the field has
no global forward solutions. -/
example : ¬ IsLocallyAttractive (fun x : ℝ => 1 + x ^ 2) 0 := by
  intro h
  have hzero := h.1.1
  norm_num at hzero

/-- A stable equilibrium supplies a forward solution for every nearby initial value. -/
example {F : ℝ → ℝ} {e : ℝ} (h : IsLyapunovStable F e) :
    ∃ r > 0, ∀ y, dist y e < r →
      ∃ x : ℝ → ℝ, x 0 = y ∧ IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) :=
  h.1.2

/-- Local attraction also rules out a lack of forward solutions near the equilibrium. -/
example {F : ℝ → ℝ} {e : ℝ} (h : IsLocallyAttractive F e) :
    ∃ r > 0, ∀ y, dist y e < r →
      ∃ x : ℝ → ℝ, x 0 = y ∧ IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) :=
  h.1.2

private noncomputable def params : Params where
  Λ := 2
  κ := 0
  δ := 1 / 2
  β₀ := 1
  γ := 1
  ρ := 0
  η := 2
  α := 1
  μ := 1
  μP := 1
  θ := 1
  ψ := 1
  lam := 1
  h := 1
  Kh := 1
  T := 1
  That := 1
  σT := 1

private theorem params_hyps : ParamHyps params := by
  constructor <;> norm_num [params]

example : r0Spec params params.β₀ = 1 / 4 := by
  rw [(r0_and_backwardBifurcation params params_hyps).1]
  norm_num [r0Closed, transRate, climatePi, params]

example : r0Closed params (transRate params (betaStar params)) = 1 :=
  (r0_and_backwardBifurcation params params_hyps).2.1

example (b : ℝ) : field params ![0, 2, 0, 0, 0, 0] b = 0 := by
  have h := (r0_and_backwardBifurcation params params_hyps).2.2.1 b
  norm_num [dfe, params] at h ⊢
  exact h

end DomainsTest.Biology.Epidemiology.BlackSigatokaBackwardBifurcation
