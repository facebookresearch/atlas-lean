/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.HartwickRule
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Tests for the Hartwick rule

In the one-good economy with technology `c + k̇ ≤ 2k` and utility `u(c) = c`, the path
`c = k = eᵗ` is competitive at prices `p = q = e^(-2t)`; its utility rises, so by the generalized
Hartwick result its value of net investment `q k̇ = e^(-t)` is not constant. The stationary path
`c = 2`, `k = 1` follows the Hartwick rule, and its utility is constant.
-/

@[expose] public noncomputable section

open Set Matrix Domains.Economics.HartwickRule

namespace DomainsTest.Economics.HartwickRule

/-- The economy with one consumption good and one capital good, technology `c + k̇ ≤ 2k` and
utility `u(c) = c`. -/
def akEconomy : Economy 1 1 where
  F := {x | 0 ≤ x.1 0 ∧ 0 ≤ x.2.1 0 ∧ x.1 0 + x.2.2 0 ≤ 2 * x.2.1 0}
  u := fun c => c 0
  isClosed_F := by
    rw [ofPred_and, ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  convex_F := by
    intro x hx y hy a b ha hb _
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨g1, g2, g3⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ a * x.1 0 + b * y.1 0
      nlinarith [mul_nonneg ha h1, mul_nonneg hb g1]
    · show 0 ≤ a * x.2.1 0 + b * y.2.1 0
      nlinarith [mul_nonneg ha h2, mul_nonneg hb g2]
    · show a * x.1 0 + b * y.1 0 + (a * x.2.2 0 + b * y.2.2 0) ≤ 2 * (a * x.2.1 0 + b * y.2.1 0)
      nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left g3 hb]
  c_nonneg := fun x hx i => by rw [Subsingleton.elim i 0]; exact hx.1
  k_nonneg := fun x hx i => by rw [Subsingleton.elim i 0]; exact hx.2.1
  free_disposal := fun c k i i' h hi => ⟨h.1, h.2.1, by linarith [h.2.2, hi 0]⟩
  strictMonoOn_u := fun c _ c' _ hcc => by
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.1 hcc
    refine lt_of_le_of_ne (hle 0) fun h => hne ?_
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  concaveOn_u := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).concaveOn
    (convex_Ici (0 : Fin 1 → ℝ))
  differentiable_u := differentiable_apply 0

private lemma deriv_exp_path : deriv (fun t : ℝ => fun _ : Fin 1 => Real.exp t) =
    fun t => fun _ => Real.exp t := by
  funext t
  exact (hasDerivAt_pi.2 fun _ => Real.hasDerivAt_exp t).deriv

private lemma hasDerivAt_exp_path (t : ℝ) :
    HasDerivAt (fun t : ℝ => fun _ : Fin 1 => Real.exp t) (fun _ => Real.exp t) t :=
  hasDerivAt_pi.2 fun _ => Real.hasDerivAt_exp t

private lemma hasDerivAt_price (t : ℝ) :
    HasDerivAt (fun t : ℝ => fun _ : Fin 1 => Real.exp (-2 * t)) (fun _ => -2 * Real.exp (-2 * t))
      t := by
  refine hasDerivAt_pi.2 fun _ => ?_
  have h := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  simp only [id, mul_one] at h
  rw [mul_comm]
  exact h

private lemma deriv_price : deriv (fun t : ℝ => fun _ : Fin 1 => Real.exp (-2 * t)) =
    fun t => fun _ => -2 * Real.exp (-2 * t) :=
  funext fun t => (hasDerivAt_price t).deriv

/-- The path `c = k = eᵗ` is competitive during `(0, 1)` at discount factors and prices
`e^(-2t)`. -/
theorem exp_path_isCompetitive : akEconomy.IsCompetitive 1 (fun t _ => Real.exp t)
    (fun t _ => Real.exp t) (fun t => Real.exp (-2 * t)) (fun t _ => Real.exp (-2 * t))
    (fun t _ => Real.exp (-2 * t)) := by
  refine ⟨⟨rfl, fun t ht => ⟨(hasDerivAt_exp_path t).differentiableAt.differentiableWithinAt, ?_⟩⟩,
    fun t _ => ⟨(hasDerivAt_price t).differentiableAt, Real.exp_pos _,
      fun _ => (Real.exp_pos _).le, fun _ => (Real.exp_pos _).le, fun c' _ => ?_, fun x hx => ?_⟩⟩
  · rw [(hasDerivAt_exp_path t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    refine ⟨(Real.exp_pos t).le, (Real.exp_pos t).le, ?_⟩
    show Real.exp t + Real.exp t ≤ 2 * Real.exp t
    linarith
  · simp [akEconomy, dotProduct]
  · rw [deriv_exp_path, deriv_price]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    obtain ⟨-, -, h⟩ := hx
    have he := Real.exp_pos (-2 * t)
    nlinarith

-- Along `c = k = eᵗ`, `p ċ + (q k̇)˙ = 0` at `t = 1/2`, and the utility `eᵗ` is not constant, so
-- the generalized Hartwick investment rule is not followed during `(0, 1)`.
example : (fun _ : Fin 1 => Real.exp (-2 * (1 / 2))) ⬝ᵥ
      deriv (fun t : ℝ => fun _ : Fin 1 => Real.exp t) (1 / 2) +
      deriv (valueOfNetInvestment (fun t (_ : Fin 1) => Real.exp (-2 * t))
        fun t (_ : Fin 1) => Real.exp t) (1 / 2) =
      0 ∧
    ¬ akEconomy.FollowsGeneralizedHartwickRule 1 (fun t _ => Real.exp t) (fun t _ => Real.exp t)
      (fun t => Real.exp (-2 * t)) (fun t _ => Real.exp (-2 * t))
      (fun t _ => Real.exp (-2 * t)) := by
  have h := akEconomy.hartwick_result one_pos exp_path_isCompetitive
    (fun t _ => (hasDerivAt_exp_path t).differentiableAt)
    (fun t _ => by rw [deriv_exp_path]; exact (hasDerivAt_exp_path t).differentiableAt)
  refine ⟨h.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩, fun hG => ?_⟩
  have := h.2.2.2.1 hG (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [akEconomy] at this
  have := Real.exp_injective this
  norm_num at this

-- The first-order condition for consumption along `c = k = eᵗ`: `μ ∂u/∂c = p`.
example : ∀ t ∈ Ioo (0 : ℝ) 1, Real.exp (-2 * t) *
    fderiv ℝ akEconomy.u ((fun t (_ : Fin 1) => Real.exp t) t) (Pi.single 0 1) =
    Real.exp (-2 * t) := by
  have h := akEconomy.hartwick_result one_pos exp_path_isCompetitive
    (fun t _ => (hasDerivAt_exp_path t).differentiableAt)
    (fun t _ => by rw [deriv_exp_path]; exact (hasDerivAt_exp_path t).differentiableAt)
  exact fun t ht => h.1 t ht 0 (Real.exp_pos t)

/-- The stationary path `c = 2`, `k = 1` follows the Hartwick rule during `(0, 1)` at discount
factors and prices `e^(-2t)`. -/
theorem stationary_followsHartwickRule : akEconomy.FollowsHartwickRule 1 (fun _ _ => 2)
    (fun _ _ => 1) (fun t => Real.exp (-2 * t)) (fun t _ => Real.exp (-2 * t))
    (fun t _ => Real.exp (-2 * t)) := by
  have hk : deriv (fun _ : ℝ => fun _ : Fin 1 => (1 : ℝ)) = fun _ => 0 := by
    funext t
    exact deriv_const t _
  refine ⟨⟨⟨rfl, fun t _ => ⟨differentiableWithinAt_const _, ?_⟩⟩,
    fun t _ => ⟨(hasDerivAt_price t).differentiableAt, Real.exp_pos _,
      fun _ => (Real.exp_pos _).le, fun _ => (Real.exp_pos _).le, fun c' _ => ?_, fun x hx => ?_⟩⟩,
    fun t _ => ?_⟩
  · rw [show derivWithin (fun _ : ℝ => fun _ : Fin 1 => (1 : ℝ)) (Ici 0) t = 0 from
      (hasDerivWithinAt_const t (Ici 0) _).derivWithin (uniqueDiffOn_Ici 0 t ‹_›)]
    refine ⟨?_, ?_, ?_⟩
    · show (0 : ℝ) ≤ 2
      norm_num
    · show (0 : ℝ) ≤ 1
      norm_num
    · show (2 : ℝ) + 0 ≤ 2 * 1
      norm_num
  · simp [akEconomy, dotProduct]
  · rw [hk, deriv_price]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.zero_apply]
    obtain ⟨-, -, h⟩ := hx
    have he := Real.exp_pos (-2 * t)
    nlinarith
  · simp [valueOfNetInvestment, hk]

-- The Hartwick result: along the stationary path, utility is constant during `(0, 1)`.
example : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    akEconomy.u ((fun _ _ => 2 : ℝ → Fin 1 → ℝ) s) =
      akEconomy.u ((fun _ _ => 2 : ℝ → Fin 1 → ℝ) t) :=
  (akEconomy.hartwick_result one_pos stationary_followsHartwickRule.1
    (fun _ _ => differentiableAt_const _)
    (fun t _ => by
      have : deriv (fun _ : ℝ => fun _ : Fin 1 => (1 : ℝ)) = fun _ => 0 :=
        funext fun t => deriv_const t _
      rw [this]
      exact differentiableAt_const _)).2.2.1 stationary_followsHartwickRule

end DomainsTest.Economics.HartwickRule
