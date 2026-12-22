/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.LargeFirmSorting
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Tests for the assignment economy with large firms

The output function `F (x, y, l, r) = √(l r)` meets every condition of the definition: it is
smooth on `(0, ∞)⁴`, has constant returns, `F₃₃ = -√r / (4 l √l) < 0`, and
`F₃ = √r / (2 √l)` tends to `∞` as `l → 0⁺` and to `0` as `l → ∞`. So economies exist. With one
worker type and one firm type, both of mass one, the wage `1 / 2` and the allocation that puts the
firms' unit of resource on all the workers, at intensity `1`, form an equilibrium that meets the
conditions of the efficiency theorem.
-/

namespace DomainsTest.Economics.Labor.LargeFirmSorting

open MeasureTheory Set Filter Topology Domains.Economics.LargeFirmSorting
open scoped NNReal ENNReal

private theorem deriv_sqrt_mul {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    deriv (fun l' => √(l' * r)) l = √r / (2 * √l) := by
  have heq : (fun l' => √(l' * r)) = fun l' => √l' * √r :=
    funext fun l' => Real.sqrt_mul' l' hr
  rw [heq, ((Real.hasDerivAt_sqrt hl.ne').mul_const √r).deriv]
  field_simp

private theorem deriv_deriv_sqrt_mul_neg {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    deriv (fun l => deriv (fun l' => √(l' * r)) l) l < 0 := by
  have hev : (fun l => deriv (fun l' => √(l' * r)) l) =ᶠ[𝓝 l] fun l => √r / (2 * √l) :=
    eventually_of_mem (Ioi_mem_nhds hl) fun l' hl' => deriv_sqrt_mul hl' hr.le
  rw [hev.deriv_eq]
  have hsl : 0 < √l := Real.sqrt_pos.2 hl
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hd : HasDerivAt (fun l => 2 * √l) (2 * (1 / (2 * √l))) l :=
    (Real.hasDerivAt_sqrt hl.ne').const_mul 2
  have h2 : (2 : ℝ) * √l ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun l => √r / (2 * √l))
      ((0 * (2 * √l) - √r * (2 * (1 / (2 * √l)))) / (2 * √l) ^ 2) l :=
    (hasDerivAt_const l √r).div hd h2
  rw [hdiv.deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : 0 < √r * (2 * (1 / (2 * √l))) := by positivity
  linarith

private theorem continuousOn_sqrt_mul (r : ℝ) :
    ContinuousOn (fun l : ℝ => √(l * r)) (Ioi 0) :=
  (Real.continuous_sqrt.comp (continuous_id.mul continuous_const)).continuousOn

private theorem strictConcaveOn_sqrt_mul {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Ioi 0) (fun l : ℝ => √(l * r)) :=
  strictConcaveOn_of_deriv2_neg (convex_Ioi 0) (continuousOn_sqrt_mul r) fun l hl => by
    rw [interior_Ioi] at hl
    exact deriv_deriv_sqrt_mul_neg hl hr

private theorem tendsto_deriv_sqrt_mul_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun l => deriv (fun l' => √(l' * r)) l) (𝓝[>] 0) atTop := by
  have hev : (fun l => √r / (2 * √l)) =ᶠ[𝓝[>] 0] fun l => deriv (fun l' => √(l' * r)) l :=
    eventually_nhdsWithin_of_forall fun l hl => (deriv_sqrt_mul hl hr.le).symm
  refine Tendsto.congr' hev ?_
  have h₁ : Tendsto (fun l : ℝ => √l) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun l hl => Real.sqrt_pos.2 hl⟩
  have h₂ := (tendsto_inv_nhdsGT_zero.comp h₁).const_mul_atTop
    (by positivity : (0 : ℝ) < √r / 2)
  refine h₂.congr fun l => ?_
  simp only [Function.comp_apply]
  rw [div_mul_eq_div_div, div_eq_mul_inv (√r / 2)]

private theorem tendsto_deriv_sqrt_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun l => deriv (fun l' => √(l' * r)) l) atTop (𝓝 0) := by
  have hev : (fun l => √r / (2 * √l)) =ᶠ[atTop] fun l => deriv (fun l' => √(l' * r)) l :=
    eventually_atTop.2 ⟨1, fun l hl => (deriv_sqrt_mul (by linarith) hr.le).symm⟩
  refine Tendsto.congr' hev ?_
  have h := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (√r / 2)
  rw [mul_zero] at h
  refine h.congr fun l => ?_
  simp only [Function.comp_apply]
  rw [div_mul_eq_div_div, div_eq_mul_inv (√r / 2)]

-- The economy with one worker type and one firm type, both of mass one at type `1`, and the output
-- function `F (x, y, l, r) = √(l r)`.
private noncomputable def sqrtEconomy : LargeFirmEconomy where
  Hw := Measure.dirac 1
  Hf := Measure.dirac 1
  F p := √(p.2.2.1 * p.2.2.2)
  contDiffOn p hp := by
    have hl : 0 < p.2.2.1 := hp.2.2.1
    have hr : 0 < p.2.2.2 := hp.2.2.2
    have hmul : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 * p.2.2.2 :=
      contDiff_snd.snd.fst.mul contDiff_snd.snd.snd
    exact ((Real.contDiffAt_sqrt (mul_pos hl hr).ne').comp p hmul.contDiffAt).contDiffWithinAt
  homogeneous x y l r _ _ _ _ c hc := by
    simp only
    rw [show c * l * (c * r) = c ^ 2 * (l * r) by ring, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  deriv_deriv_labor_neg _ _ _ _ _ _ hl hr := deriv_deriv_sqrt_mul_neg hl hr
  pos _ _ _ _ _ _ hl hr := Real.sqrt_pos.2 (mul_pos hl hr)
  strictMonoOn_labor _ _ r _ _ hr a ha b _ hab :=
    Real.sqrt_lt_sqrt (mul_pos ha hr).le (mul_lt_mul_of_pos_right hab hr)
  strictMonoOn_resource _ _ l _ _ hl a ha b _ hab :=
    Real.sqrt_lt_sqrt (mul_pos hl ha).le (mul_lt_mul_of_pos_left hab hl)
  strictConcaveOn_labor _ _ _ _ _ hr := strictConcaveOn_sqrt_mul hr
  strictConcaveOn_resource _ _ l _ _ hl := by
    have heq : (fun r : ℝ => √(l * r)) = fun r => √(r * l) := funext fun r => by rw [mul_comm]
    simp only
    rw [heq]
    exact strictConcaveOn_sqrt_mul hl
  zero_resource _ _ _ _ _ _ := by simp
  tendsto_deriv_labor_zero _ _ _ _ _ hr := tendsto_deriv_sqrt_mul_zero hr
  tendsto_deriv_labor_atTop _ _ _ _ _ hr := tendsto_deriv_sqrt_mul_atTop hr

-- Output per unit of resource is `√θ`.
example : (assignmentEconomy sqrtEconomy).f 1 1 4 = 2 := by
  show √(((4 : ℝ≥0) : ℝ) * ((1 : ℝ≥0) : ℝ)) = 2
  rw [show (((4 : ℝ≥0) : ℝ) * ((1 : ℝ≥0) : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- `F (x, y, l, r) = r f (x, y, l / r)` for `r > 0`.
example : sqrtEconomy.F (1, 1, 8, 2) = 2 * (assignmentEconomy sqrtEconomy).f 1 1 (8 / 2) := by
  have h := (assignmentEconomy sqrtEconomy).F_eq 1 1 8 2 (by norm_num)
  push_cast at h
  exact h

/-! ### An equilibrium that meets the conditions of the efficiency theorem -/

-- `√θ - θ / 2 ≤ 1 / 2`, with equality at `θ = 1`.
private theorem sqrt_sub_half_le (θ : ℝ≥0) :
    √((θ : ℝ) * ((1 : ℝ≥0) : ℝ)) - θ * ((1 / 2 : ℝ≥0) : ℝ) ≤ 1 / 2 := by
  have hs : √(θ : ℝ) ^ 2 = θ := Real.sq_sqrt θ.2
  have h := sq_nonneg (√(θ : ℝ) - 1)
  push_cast
  rw [mul_one]
  nlinarith

-- The resource of the firms of type `1` on the workers of type `1`, at intensity `1`.
private noncomputable def oneMatch : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) := Measure.dirac (1, 1, 1)

private theorem support_oneMatch : oneMatch.support ⊆ {(1, 1, 1)} :=
  Measure.support_subset_of_isClosed isClosed_singleton
    ((mem_ae_dirac_iff (measurableSet_singleton _)).2 rfl)

private theorem hired_oneMatch {A : Set ℝ≥0} (hA : MeasurableSet A) :
    ∫⁻ p in A ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂oneMatch = sqrtEconomy.Hw A := by
  rw [← lintegral_indicator (hA.prod MeasurableSet.univ), oneMatch, lintegral_dirac]
  show _ = Measure.dirac 1 A
  rw [Measure.dirac_apply' _ hA]
  by_cases h : (1 : ℝ≥0) ∈ A <;> simp [h, indicator]

private theorem marginal_oneMatch : oneMatch.map (fun p => p.2.1) = sqrtEconomy.Hf := by
  rw [oneMatch, Measure.map_dirac' measurable_snd.fst]
  rfl

private theorem isEquilibrium_oneMatch :
    (assignmentEconomy sqrtEconomy).IsEquilibrium (fun _ => 1 / 2) oneMatch := by
  refine ⟨⟨marginal_oneMatch.le, fun A hA => (hired_oneMatch hA).le⟩, fun p hp x' θ' => ?_,
    fun I hI _ => hired_oneMatch hI.measurableSet⟩
  rw [support_oneMatch hp]
  have h := sqrt_sub_half_le θ'
  have h1 : √(((1 : ℝ≥0) : ℝ) * ((1 : ℝ≥0) : ℝ)) - ((1 : ℝ≥0) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) =
      1 / 2 := by
    norm_num
  exact h.trans h1.ge

-- Every feasible allocation of the economy produces at most the output `1` of the equilibrium.
example (R' : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)) (hR' : (assignmentEconomy sqrtEconomy).Feasible R')
    (hint : Integrable (fun p => (assignmentEconomy sqrtEconomy).f p.1 p.2.1 p.2.2) R') :
    ∫ p, (assignmentEconomy sqrtEconomy).f p.1 p.2.1 p.2.2 ∂R' ≤ 1 := by
  set π : ℝ≥0 → ℝ := fun y => ⨆ q : ℝ≥0 × ℝ≥0,
    (assignmentEconomy sqrtEconomy).f q.1 y q.2 - q.2 * ((fun _ => 1 / 2 : ℝ≥0 → ℝ≥0) q.1)
  have hbdd : ∀ y, BddAbove (range fun q : ℝ≥0 × ℝ≥0 =>
      (assignmentEconomy sqrtEconomy).f q.1 y q.2 - q.2 * ((fun _ => 1 / 2 : ℝ≥0 → ℝ≥0) q.1)) :=
    fun y => ⟨1 / 2, by rintro _ ⟨q, rfl⟩; exact sqrt_sub_half_le q.2⟩
  have hπ : ∀ y, π y = 1 / 2 := fun y => by
    refine le_antisymm (ciSup_le fun q => sqrt_sub_half_le q.2) ?_
    have h := le_ciSup (hbdd y) (1, 1)
    refine le_trans (le_of_eq ?_) h
    norm_num [assignmentEconomy, sqrtEconomy]
  have hmain := integral_le_integral_of_isEquilibrium sqrtEconomy isEquilibrium_oneMatch
    (π := π) (fun _ => rfl) hbdd (fun y => by rw [hπ]; norm_num)
    (by rw [show π = fun _ => 1 / 2 from funext hπ]; exact integrable_const _)
    (integrable_const _)
    (fun B hB _ => by rw [marginal_oneMatch]) (fun A hA _ => hired_oneMatch hA)
  refine (hmain.2 R' hR' hint).trans (le_of_eq ?_)
  rw [oneMatch, integral_dirac]
  norm_num [assignmentEconomy, sqrtEconomy]

end DomainsTest.Economics.Labor.LargeFirmSorting
