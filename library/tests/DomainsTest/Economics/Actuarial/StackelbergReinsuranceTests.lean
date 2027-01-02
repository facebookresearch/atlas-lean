/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.StackelbergReinsurance
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Actuarial.StackelbergReinsuranceTests

open Actuarial.StackelbergReinsurance MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- The exponential utility `x ↦ 1 - exp (-x)` is a utility function of the game: it is smooth,
strictly increasing and strictly concave, its derivative `exp (-x)` tends to `+∞` at `-∞` and to
`0` at `+∞`. -/
theorem isGameUtility_one_sub_exp_neg : IsGameUtility (fun x : ℝ => 1 - Real.exp (-x)) := by
  have hd : deriv (fun x : ℝ => 1 - Real.exp (-x)) = fun x => Real.exp (-x) := by
    funext x
    have h := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
    simpa using h.deriv
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    simp only
    linarith
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
      (fun h => hxy (neg_injective h)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have e : -(a * x + b * y) = a * -x + b * -y := by ring
    rw [e]
    nlinarith
  · rw [hd]
    exact Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
  · rw [hd]
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- Under the standing assumptions, for `t ≤ T` the interval `[c t, g t]` of admissible premiums is
nonempty: `c t ≤ g t`, since `θ t ≤ η t` and `a t > 0`. -/
theorem c_le_g {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {m : Params Ω} (hm : IsModel P F B m) {t : ℝ≥0} (ht : t ≤ m.T) (ω : Ω) :
    m.c t ω ≤ m.g t ω := by
  have h1 := hm.θ_le_η t ht ω
  have h2 := hm.pos_a t ht ω
  unfold Params.c Params.g
  nlinarith

/-- A constant proportion in `[0, 1]` is a retention strategy. -/
theorem isRetentionStrategy_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    (m : Params Ω) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IsRetentionStrategy F m (fun _ _ => r) :=
  ⟨isProgressive_const F r, fun _ _ _ => ⟨h0, h1⟩⟩

end Actuarial.StackelbergReinsuranceTests
