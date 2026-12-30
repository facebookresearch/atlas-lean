/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Resources.ExtractionEfficiency
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.NormNum

open Set Extraction Domains.Economics.Resources

noncomputable section
namespace ExtractionTest

private def q (a x : ℝ) : ℝ := a * x - x ^ 2

private lemma dq (a : ℝ) : deriv (q a) = fun x => a - 2 * x := by
  funext x
  unfold q
  rw [deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_mul_id, deriv_pow_field]
  norm_num

-- At the origin the resource marginal is exp t. Switching on the stock effect adds another
-- exp t in the numerator, so the capital marginal consistent with efficiency is 2 instead of 1.
private def path (on : Bool) : Extraction.Path where
  f k r s t := q (if on then 2 else 1) k + q (Real.exp t) r +
    (if on then q (Real.exp t) s else 0) + 1
  K _ := 0
  S _ := 0
  R _ := 0
  C _ := 1
  N _ := 1
  g s := -s
  utility := id
  ρ := 1
  interest _ := 1

private lemma marginal (on : Bool) : (path on).resource = Real.exp := by
  funext t
  simp [Path.resource, path, dq]

private lemma feasible (on : Bool) : (path on).feasible univ := by
  intro t _
  rw [marginal]
  refine ⟨?_, differentiableAt_const _, differentiableAt_const _, Real.differentiable_exp t,
    ?_, ?_, ?_, Real.exp_pos t, ?_, ?_, ?_⟩
  · simpa [path] using hasDerivAt_const t (0 : ℝ)
  · unfold Path.ramseyDomain Path.consume
    norm_num [path, differentiableAt_const]
  · simp [path, q]
  · cases on <;> norm_num [Path.capital, path, dq]
  · norm_num [path]
  · norm_num [path, dq]
  · norm_num [path, dq]

private def owner : ResourceTaxModel where
  S₀ := 0
  g s := -s
  P := Real.exp
  i := 1
  π := 0
  θstar₀ := 1
  θhatStar := 0
  θ := 1
  differentiable_g := differentiable_neg
  deriv_g_neg _ := by simp
  π_nonneg := le_rfl
  θstar₀_pos := one_pos
  θ_pos := one_pos
  θ_le_one := le_rfl
  θhatStar_lt := by norm_num

-- With shadow price exp t, the owner's stationarity system implies the market condition.
example (t : ℝ) : (path false).green t ∧ (path false).solow t ∧ (path false).household t := by
  have rules := (path false).rules univ isOpen_univ (feasible false)
  have stat : owner.IsStationaryOn (path false).R (path false).S Real.exp univ := by
    intro r _
    exact ⟨by simp [owner, path], by simpa [owner, path] using Real.hasDerivAt_exp r⟩
  have market := rules.2.2.2 owner Real.exp rfl rfl rfl rfl (by intros; rfl) stat
    (fun r _ => Real.differentiable_exp r) (by simp [owner, path, Real.exp_ne_zero]) t trivial
  have cmp := rules.2.2.1 Real.exp (by
    intro r _
    rw [marginal]
    norm_num [Path.capital, path, dq]) t trivial
  have solow := cmp.1.mpr market
  refine ⟨(rules.1 (by intros; rfl) t trivial).mpr solow, solow, cmp.2.mp ?_⟩
  refine ⟨(feasible false t trivial).2.2.2.2.1, ?_⟩
  unfold Path.growth Path.consume
  simp [Path.capital, path, dq, logDeriv_apply]

example : (path true).green 0 ∧ ¬(path true).solow 0 := by
  have effect : (path true).effect univ := by
    intro t _
    norm_num [Path.effect, Path.stock, path, dq, Real.exp_pos]
  have h : (path true).green 0 := by
    unfold Path.green Path.net
    rw [marginal]
    norm_num [Path.capital, Path.stock, path, dq]
  exact ⟨h, ((path true).rules univ isOpen_univ (feasible true)).2.1 effect 0 trivial h⟩

example : (path false).welfare = 1 := by
  simpa [Path.welfare, Path.consume, path] using integral_exp_neg_Ioi_zero

-- Per capita consumption is 2 + t, so log utility gives η = 1 and growth 1/2 at t = 0.
example :
    let a := { path false with C := fun t => 4 + 2 * t, N := fun _ => 2, utility := Real.log }
    a.eta 0 = 1 ∧ a.growth 0 = 1 / 2 := by
  intro a
  have h : deriv Real.log = fun c => c⁻¹ := funext Real.deriv_log
  unfold Path.eta Path.growth Path.consume
  norm_num [MathlibExt.Economics.Consumer.pointElasticity, logDeriv_apply, a, h, deriv_inv,
    deriv_div_const]

example (a : Extraction.Path) (t : ℝ) (h : a.net t = 0) : ¬a.green t ∧ ¬a.solow t :=
  ⟨fun hg => hg.1 h, fun hs => hs.1 h⟩

example (a : Extraction.Path) (t : ℝ) (h : deriv a.utility (a.consume t) = 0) :
    ¬a.normative t ∧ ¬a.household t :=
  ⟨fun hn => hn.1.2.2.2.1 h, fun hh => hh.1.2.2.2.1 h⟩

end ExtractionTest
