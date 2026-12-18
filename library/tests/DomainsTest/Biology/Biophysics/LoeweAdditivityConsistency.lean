/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.LoeweAdditivityConsistency

/-! Tests for the Loewe additivity consistency condition: the Hill curves `x / (1 + x)`,
`x / (2 + x)` and `x ^ 2 / (1 + x ^ 2)` in the source's four-parameter form, their
response-equivalent doses, the consistency condition for the pair with equal slopes, the general
isobole equation for that pair, the decreasing pair of the source's Figure 1, explicit values of
the two null response surfaces showing that the condition fails for the pair with different
slopes, and curves with different maximal effects. -/

open Set

namespace DomainsTest.Biology.Biophysics.LoeweAdditivityConsistency

open Domains.Biology.Biophysics.LoeweAdditivityConsistency

/-- The Hill curve with baseline `0`, maximal effect `1`, half-maximal dose `e` and slope `s`. -/
private noncomputable def loeweTestHill (e s : ℝ) (x : ℝ) : ℝ :=
  1 + (0 - 1) / (1 + (x / e) ^ s)

private theorem loeweTestHill_eq (e s : ℝ) :
    ∀ x, 0 ≤ x → loeweTestHill e s x = 1 + (0 - 1) / (1 + (x / e) ^ s) :=
  fun _ _ => rfl

private theorem loeweTestHill_one_one {x : ℝ} (hx : 0 ≤ x) : loeweTestHill 1 1 x = x / (1 + x) := by
  have : 0 < 1 + x := by linarith
  rw [loeweTestHill, div_one, Real.rpow_one]
  field_simp
  ring

private theorem loeweTestHill_two_one {x : ℝ} (hx : 0 ≤ x) : loeweTestHill 2 1 x = x / (2 + x) := by
  have : 0 < 2 + x := by linarith
  rw [loeweTestHill, Real.rpow_one]
  field_simp
  ring

private theorem loeweTestHill_one_two (x : ℝ) : loeweTestHill 1 2 x = x ^ 2 / (1 + x ^ 2) := by
  have : 0 < 1 + x ^ 2 := by positivity
  rw [loeweTestHill, div_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

-- The standing assumptions for a test curve, from the theorem's Hill clause.
private theorem loeweTestHill_props (e s : ℝ) (he : 0 < e) (hs : 0 < s) :
    ContinuousOn (loeweTestHill e s) (Ici 0) ∧
      (StrictMonoOn (loeweTestHill e s) (Ici 0) ∨ StrictAntiOn (loeweTestHill e s) (Ici 0)) ∧
      loeweTestHill e s 0 = 0 ∧ Filter.Tendsto (loeweTestHill e s) Filter.atTop (nhds 1) :=
  let h := loewe_additivity_consistency_condition.2.1 (loeweTestHill e s) 0 1 e s he hs
    zero_ne_one (loeweTestHill_eq e s)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Equal slopes: the condition holds -/

/-- Curves differing only in the half-maximal dose satisfy the consistency condition. -/
example : LoeweConsistent (loeweTestHill 1 1) (loeweTestHill 2 1) := by
  have hH := loewe_additivity_consistency_condition.2.2 (loeweTestHill 1 1)
    (loeweTestHill 2 1) 0 1 1 1 0 1 2 1 one_pos one_pos zero_ne_one two_pos one_pos zero_ne_one
    (loeweTestHill_eq 1 1) (loeweTestHill_eq 2 1)
  exact (hH.2.2 rfl rfl).1.2 rfl

/-- Dose `2` of `x / (2 + x)` is equivalent to dose `1` of `x / (1 + x)`: both give `1 / 2`. -/
example : equivDose (loeweTestHill 1 1) (loeweTestHill 2 1) 2 = 1 := by
  have hH := loewe_additivity_consistency_condition.2.2 (loeweTestHill 1 1)
    (loeweTestHill 2 1) 0 1 1 1 0 1 2 1 one_pos one_pos zero_ne_one two_pos one_pos zero_ne_one
    (loeweTestHill_eq 1 1) (loeweTestHill_eq 2 1)
  rw [(hH.2.2 rfl rfl).2 rfl 2 two_pos.le]
  norm_num

private theorem loeweTest_val : loeweTestHill 1 1 1 = loeweTestHill 2 1 2 := by
  rw [loeweTestHill_one_one zero_le_one, loeweTestHill_two_one two_pos.le]
  norm_num

/-- The same value from the uniqueness of the equivalent dose, with the responses computed. -/
example : equivDose (loeweTestHill 1 1) (loeweTestHill 2 1) 2 = 1 := by
  have p₁ := loeweTestHill_props 1 1 one_pos one_pos
  have p₂ := loeweTestHill_props 2 1 two_pos one_pos
  have hG := loewe_additivity_consistency_condition.1 _ _ 1 p₁.1 p₂.1 p₁.2.1 p₂.2.1
    (p₁.2.2.1.trans p₂.2.2.1.symm) p₁.2.2.2 p₂.2.2.2
  exact ((hG.1 2 two_pos.le).2.2 1 zero_le_one loeweTest_val).symm

/-- The equivalent dose of the zero dose is zero. -/
example : equivDose (loeweTestHill 1 2) (loeweTestHill 3 1) 0 = 0 := by
  have p₁ := loeweTestHill_props 1 2 one_pos two_pos
  have p₂ := loeweTestHill_props 3 1 three_pos one_pos
  have hG := loewe_additivity_consistency_condition.1 _ _ 1 p₁.1 p₂.1 p₁.2.1 p₂.2.1
    (p₁.2.2.1.trans p₂.2.2.1.symm) p₁.2.2.2 p₂.2.2.2
  refine ((hG.1 0 le_rfl).2.2 0 le_rfl ?_).symm
  simp [loeweTestHill]

/-- For the consistent pair, the general isobole equation at the doses `(1, 2)` is solved by the
response `2 / 3` of `x / (1 + x)` at the total dose `1 + 1 / 2 * 2 = 2`, and by no other
response. -/
example (y : ℝ) (hy : y ∈ loeweTestHill 1 1 '' Ici 0) :
    1 / Function.invFunOn (loeweTestHill 1 1) (Ici 0) y +
        2 / Function.invFunOn (loeweTestHill 2 1) (Ici 0) y = 1 ↔ y = 2 / 3 := by
  have p₁ := loeweTestHill_props 1 1 one_pos one_pos
  have p₂ := loeweTestHill_props 2 1 two_pos one_pos
  have hG := loewe_additivity_consistency_condition.1 _ _ 1 p₁.1 p₂.1 p₁.2.1 p₂.2.1
    (p₁.2.2.1.trans p₂.2.2.1.symm) p₁.2.2.2 p₂.2.2.2
  have hH := loewe_additivity_consistency_condition.2.2 (loeweTestHill 1 1)
    (loeweTestHill 2 1) 0 1 1 1 0 1 2 1 one_pos one_pos zero_ne_one two_pos one_pos zero_ne_one
    (loeweTestHill_eq 1 1) (loeweTestHill_eq 2 1)
  obtain ⟨c, -, hg, hsurf, -, hgi⟩ := hG.2.2.2.2.2 ((hH.2.2 rfl rfl).1.2 rfl)
  have hc : c = 1 / 2 := by
    have h1 := hg 2 two_pos.le
    have h2 := (hG.1 2 two_pos.le).2.2 1 zero_le_one loeweTest_val
    linarith
  rw [hgi y hy 1 2 zero_le_one two_pos.le (Or.inl one_ne_zero),
    (hsurf 1 2 zero_le_one two_pos.le).1, hc, show (1 : ℝ) + 1 / 2 * 2 = 2 by norm_num,
    loeweTestHill_one_one two_pos.le]
  norm_num

/-! ### Decreasing curves: the source's Figure 1 -/

/-- The decreasing Hill curve with baseline `1`, maximal effect `0`, slope `2` and half-maximal
dose `e`, as in the source's Figure 1 (`e = 1` and `e = 2`). -/
private noncomputable def loeweTestFig (e : ℝ) (x : ℝ) : ℝ :=
  0 + (1 - 0) / (1 + (x / e) ^ (2 : ℝ))

private theorem loeweTestFig_eq (e : ℝ) :
    ∀ x, 0 ≤ x → loeweTestFig e x = 0 + (1 - 0) / (1 + (x / e) ^ (2 : ℝ)) :=
  fun _ _ => rfl

/-- The curve decreases from `1` at zero dose to `1 / 2` at its half-maximal dose. -/
example : loeweTestFig 2 0 = 1 ∧ loeweTestFig 2 2 = 1 / 2 := by
  constructor <;> norm_num [loeweTestFig]

/-- The two curves of the source's Figure 1 satisfy the consistency condition. -/
example : LoeweConsistent (loeweTestFig 1) (loeweTestFig 2) := by
  have hH := loewe_additivity_consistency_condition.2.2 (loeweTestFig 1) (loeweTestFig 2) 1 0 1 2
    1 0 2 2 one_pos two_pos one_ne_zero two_pos two_pos one_ne_zero (loeweTestFig_eq 1)
    (loeweTestFig_eq 2)
  exact (hH.2.2 rfl rfl).1.2 rfl

/-- For them, dose `2` of compound 2 is equivalent to dose `1` of compound 1: both give `1 / 2`. -/
example : equivDose (loeweTestFig 1) (loeweTestFig 2) 2 = 1 := by
  have hH := loewe_additivity_consistency_condition.2.2 (loeweTestFig 1) (loeweTestFig 2) 1 0 1 2
    1 0 2 2 one_pos two_pos one_ne_zero two_pos two_pos one_ne_zero (loeweTestFig_eq 1)
    (loeweTestFig_eq 2)
  rw [(hH.2.2 rfl rfl).2 rfl 2 two_pos.le]
  norm_num

/-! ### Different slopes: the condition fails -/

/-- Curves with slopes `1` and `2` violate the consistency condition. -/
example : ¬ LoeweConsistent (loeweTestHill 1 1) (loeweTestHill 1 2) := by
  have hH := loewe_additivity_consistency_condition.2.2 (loeweTestHill 1 1)
    (loeweTestHill 1 2) 0 1 1 1 0 1 1 2 one_pos one_pos zero_ne_one one_pos two_pos zero_ne_one
    (loeweTestHill_eq 1 1) (loeweTestHill_eq 1 2)
  rw [(hH.2.2 rfl rfl).1]
  norm_num

/-- An explicit violation: at the doses `(1, 1)`, where both curves give `1 / 2` and each dose is
its own equivalent, the two surfaces are `x / (1 + x)` at `2`, that is `2 / 3`, and
`x ^ 2 / (1 + x ^ 2)` at `2`, that is `4 / 5`. -/
example : surfaceTwoToOne (loeweTestHill 1 1) (loeweTestHill 1 2) 1 1 = 2 / 3 ∧
    surfaceOneToTwo (loeweTestHill 1 1) (loeweTestHill 1 2) 1 1 = 4 / 5 := by
  have p₁ := loeweTestHill_props 1 1 one_pos one_pos
  have p₂ := loeweTestHill_props 1 2 one_pos two_pos
  have hG := loewe_additivity_consistency_condition.1 _ _ 1 p₁.1 p₂.1 p₁.2.1 p₂.2.1
    (p₁.2.2.1.trans p₂.2.2.1.symm) p₁.2.2.2 p₂.2.2.2
  obtain ⟨h₂, h₁, -⟩ := hG
  have hval : loeweTestHill 1 1 1 = loeweTestHill 1 2 1 := by
    rw [loeweTestHill_one_one zero_le_one, loeweTestHill_one_two 1]
    norm_num
  have e₂ : equivDose (loeweTestHill 1 1) (loeweTestHill 1 2) 1 = 1 :=
    ((h₂ 1 zero_le_one).2.2 1 zero_le_one hval).symm
  have e₁ : equivDose (loeweTestHill 1 2) (loeweTestHill 1 1) 1 = 1 :=
    ((h₁ 1 zero_le_one).2.2 1 zero_le_one hval.symm).symm
  rw [surfaceTwoToOne, surfaceOneToTwo, e₂, e₁, show (1 : ℝ) + 1 = 2 by norm_num,
    loeweTestHill_one_one two_pos.le, loeweTestHill_one_two 2]
  norm_num

/-- Hill curves with the same baseline but different maximal effects are not shifts of each other
on the log-dose axis. -/
example : ¬ ∃ c > 0, ∀ u, loeweTestHill 1 1 (Real.exp u) =
    (fun x => 2 + (0 - 2) / (1 + (x / 1) ^ (1 : ℝ))) (Real.exp (Real.log c + u)) := by
  rw [(loewe_additivity_consistency_condition.2.2 (fun x => 2 + (0 - 2) / (1 + (x / 1) ^ (1 : ℝ)))
    (loeweTestHill 1 1) 0 2 1 1 0 1 1 1 one_pos one_pos (by norm_num) one_pos one_pos
    zero_ne_one (fun _ _ => rfl) (loeweTestHill_eq 1 1)).1]
  norm_num

end DomainsTest.Biology.Biophysics.LoeweAdditivityConsistency
