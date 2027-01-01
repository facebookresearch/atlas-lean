/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear.Permanence
import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the positivity, boundedness and permanence of the allelopathic phytoplankton model
with fear: solutions that start in the unit square stay there; positivity needs both species at the
start; at `a = 4/5`, `b = 1/2`, `k = 1/5`, `m = 1/2`, so `k* = 1/4`, both species persist for
`c = 1/2`, and the system is not permanent for `c = 2`. -/

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear Filter Topology
open MathlibExt.Analysis.ODE (IsForwardSolution)
open MathlibExt.Biology.Dynamics.PlanarStability

namespace DomainsTest.Biology.Dynamics.AllelopathicPhytoplanktonFear.Permanence

-- The part `0 < x, y ≤ 1` of the unit square is forward invariant.
example {a b c k m : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) (hm : 0 < m)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsForwardSolution (field a b c k m) γ) (h₀ : ∀ i, 0 < γ 0 i)
    (h₁ : ∀ i, γ 0 i ≤ 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) : 0 < γ t i ∧ γ t i ≤ 1 := by
  obtain ⟨hx, hy, hx1, hy1⟩ :=
    (positivity_boundedness_permanence ha hb hc hk hm).2.1 γ hγ (h₀ 0) (h₀ 1) t ht
  rw [max_eq_right (h₁ _)] at hx1 hy1
  fin_cases i
  exacts [⟨hx, hx1⟩, ⟨hy, hy1⟩]

-- Positivity needs both species at the start: the first species alone can stay at rest at `(1, 0)`.
example (a b c k m : ℝ) :
    ∃ γ, IsForwardSolution (field a b c k m) γ ∧ 0 < γ 0 0 ∧ ∀ t, γ t 1 = 0 := by
  have h : field a b c k m ![1, 0] = 0 := by ext i; fin_cases i <;> simp [field]
  exact ⟨fun _ => ![1, 0], fun t _ => by simpa [h] using hasDerivAt_const t (![1, 0] : Fin 2 → ℝ),
    by simp, by simp⟩

-- Weak fear `k = 1/5 < k*` and weak competition `c = 1/2 < 1`: there is a level `δ > 0` that both
-- species eventually stay at or above, whatever their positive initial densities.
example : ∃ δ > 0, ∀ γ, IsForwardSolution (field (4 / 5) (1 / 2) (1 / 2) (1 / 5) (1 / 2)) γ →
    0 < γ 0 0 → 0 < γ 0 1 → ∀ᶠ t in atTop, δ ≤ γ t 0 ∧ δ ≤ γ t 1 := by
  obtain ⟨m₀, M₀, hm₀, -, h⟩ := (positivity_boundedness_permanence (a := 4 / 5) (b := 1 / 2)
    (c := 1 / 2) (k := 1 / 5) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2 (by norm_num) (by norm_num)
  refine ⟨m₀ / 2, half_pos hm₀, fun γ hγ hx hy => ?_⟩
  filter_upwards [h γ hγ hx hy (m₀ / 2) (half_pos hm₀)] with t ht
  constructor <;> linarith [(ht 0).1, (ht 1).1]

-- Strong competition `c = 2`: the system is not permanent, as solutions that start near `(0, 1)`
-- tend to it. So the hypothesis `c < 1` cannot be dropped.
example : ¬ IsPermanent (4 / 5) (1 / 2) 2 (1 / 5) (1 / 2) := by
  rintro ⟨m₀, M₀, hm₀, -, h⟩
  obtain ⟨heq, hder, -, -, -, -, -, -, hnode, -⟩ := dynamics_stability_saddleNode.2.1 (4 / 5)
    (1 / 2) 2 (1 / 5) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ : (jacobian (4 / 5) (1 / 2) 2 (1 / 5) (1 / 2) 0 1).IsHurwitz := by
    rw [isHurwitz_iff_isLinearlyStable, isLinearlyStable_iff_linearType]
    exact Or.inl (hnode (by norm_num))
  obtain ⟨δ, C, α, hδ, -, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
      ((heq 0 1 (Or.inl rfl)).2 (by simp)) (hder 0 1 (by norm_num)) hJ
  obtain ⟨γ, hγ, hγ₀⟩ := (positivity_boundedness_permanence (a := 4 / 5) (b := 1 / 2) (c := 2)
    (k := 1 / 5) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).1 ![δ / 2, 1] (half_pos hδ) one_pos
  have hstart : ‖γ 0 - ![0, 1]‖ < δ := by
    rw [hγ₀, pi_norm_lt_iff hδ]
    intro i
    fin_cases i <;> simp [abs_of_pos hδ, hδ]
  have hx : Tendsto (fun t => γ t 0) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    have hbound := (hexp.const_mul C).mul_const ‖γ 0 - ![0, 1]‖
    rw [mul_zero, zero_mul] at hbound
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_) hbound
    have hcoord := norm_le_pi_norm (γ t - ![0, 1]) 0
    rw [Pi.sub_apply, Matrix.cons_val_zero, sub_zero] at hcoord
    exact hcoord.trans (hdecay γ hγ hstart t ht)
  have hlow := h γ hγ (by simp [hγ₀, hδ]) (by simp [hγ₀]) (m₀ / 2) (half_pos hm₀)
  obtain ⟨t, ht, ht'⟩ := (hlow.and (hx.eventually_lt_const (half_pos hm₀))).exists
  linarith [(ht 0).1]

end DomainsTest.Biology.Dynamics.AllelopathicPhytoplanktonFear.Permanence
