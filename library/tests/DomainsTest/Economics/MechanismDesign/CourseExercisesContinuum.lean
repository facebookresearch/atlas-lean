/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyer
meta import Domains.Economics.MechanismDesign.TwoValueBuyer
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Course exercise 13.1: the optimal menus at high-type mass `1/3`

For the buyer with values `1` and `3` and high-type probability `1/3`, the optimal revenue over
all probability menus satisfying participation and both incentive constraints is `1`, and the
menus attaining it are exactly `(x_L, x_L; 1, 3 − 2 x_L)` with `0 ≤ x_L ≤ 1`. The posted prices
`1` and `3` are the endpoints `x_L = 1` and `x_L = 0`.
-/

@[expose] public section

namespace DomainsTest.Economics.MechanismDesign.CourseExercisesContinuum

open MathlibExt.Economics.Screening MathlibExt.Economics.TwoValueBuyer

/-- The menu `(x_L, x_L; 1, 3 − 2 x_L)`. -/
noncomputable def continuumMenu (x : ℝ) : Menu := ⟨x, x, 1, 3 - 2 * x⟩

/-- **Bound.** At high-type mass `1/3` every admissible probability menu earns at most `1`. -/
theorem revenue_le_one (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) : revenueAt (2 / 3) (1 / 3) m ≤ 1 := by
  obtain ⟨-, -, -, hqH1⟩ := hm
  obtain ⟨hL, -⟩ := hir
  obtain ⟨hHL, -⟩ := hic
  simp only [utility] at hL hHL
  unfold revenueAt
  linarith

/-- **Every point of the segment is optimal.** For `0 ≤ x ≤ 1` the menu `(x, x; 1, 3 − 2x)` is a
probability menu, individually rational and incentive compatible, and earns `1`. -/
theorem continuumMenu_optimal {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ProbabilityMenu (continuumMenu x) ∧ IndividuallyRational 1 3 (continuumMenu x) ∧
      IncentiveCompatible 1 3 (continuumMenu x) ∧
        revenueAt (2 / 3) (1 / 3) (continuumMenu x) = 1 := by
  simp only [ProbabilityMenu, IndividuallyRational, IncentiveCompatible, utility, revenueAt,
    continuumMenu]
  refine ⟨⟨h0, h1, by norm_num, le_refl _⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by ring⟩

/-- **Nothing else is optimal.** An admissible probability menu that earns `1` at high-type mass
`1/3` is `(x_L, x_L; 1, 3 − 2 x_L)` for its own `x_L ∈ [0, 1]`. -/
theorem eq_continuumMenu_of_optimal (m : Menu) (hm : ProbabilityMenu m)
    (hir : IndividuallyRational 1 3 m) (hic : IncentiveCompatible 1 3 m)
    (hrev : revenueAt (2 / 3) (1 / 3) m = 1) :
    0 ≤ m.qL ∧ m.qL ≤ 1 ∧ m = continuumMenu m.qL := by
  obtain ⟨hqL0, hqL1, -, hqH1⟩ := hm
  obtain ⟨hL, -⟩ := hir
  obtain ⟨hHL, -⟩ := hic
  simp only [utility] at hL hHL
  unfold revenueAt at hrev
  have htL : m.tL = m.qL := by linarith
  have hqH : m.qH = 1 := by linarith
  have htH : m.tH = 3 - 2 * m.qL := by linarith
  refine ⟨hqL0, hqL1, ?_⟩
  cases m
  simp only [continuumMenu] at htL hqH htH ⊢
  rw [htL, hqH, htH]

/-- **The optimal set at `1/3`.** An admissible probability menu attains the optimal revenue `1`
if and only if it is `(x, x; 1, 3 − 2x)` for some `x ∈ [0, 1]`. -/
theorem optimal_iff (m : Menu) (hm : ProbabilityMenu m) (hir : IndividuallyRational 1 3 m)
    (hic : IncentiveCompatible 1 3 m) :
    revenueAt (2 / 3) (1 / 3) m = 1 ↔ ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ m = continuumMenu x := by
  constructor
  · intro h
    obtain ⟨h0, h1, he⟩ := eq_continuumMenu_of_optimal m hm hir hic h
    exact ⟨m.qL, h0, h1, he⟩
  · rintro ⟨x, h0, h1, rfl⟩
    exact (continuumMenu_optimal h0 h1).2.2.2

/-- The posted prices `3` and `1` are the endpoints. -/
theorem endpoints : continuumMenu 0 = ⟨0, 0, 1, 3⟩ ∧ continuumMenu 1 = ⟨1, 1, 1, 1⟩ := by
  simp only [continuumMenu]; constructor <;> congr 1 <;> norm_num

end DomainsTest.Economics.MechanismDesign.CourseExercisesContinuum
