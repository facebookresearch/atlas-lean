/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for selection-scheme contexts and Mykkeltveit sets

Concrete checks, by unfolding the definitions, of the contexts selecting a new position for
binary selection schemes with windows `2` and `3`, the root of unity `r = e^{2πi/w}`, the modified
Mykkeltveit embedding, rotations, successors and alphabet complements of words, and Mykkeltveit sets
of binary words of length `2`, where `r = -1` and `P(x₀ x₁) = x₁ - x₀`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.UniversalHittingSetSchemes

open MetaMathlibExt MetaMathlibExt.UniversalHittingSet
open Domains.Biology.ComputationalBiology.UniversalHittingSetSchemes

/-! ### Contexts selecting a new position -/

/-- A binary selection scheme with window `2`: position `0` if the window starts with `true`,
else position `1`. -/
def selFirstTrue : (Fin 2 → Bool) → Fin 2 := fun W => if W 0 = true then 0 else 1

/-- In `110`, the window `11` selects position `0` and the window `10` selects position `1`, a new
position. -/
example : ![true, true, false] ∈ newContexts selFirstTrue := by
  intro i hi
  obtain rfl : i = 0 := by omega
  decide +revert

/-- In `011`, the window `01` selects position `1` and the window `11` selects the same
position. -/
example : ![false, true, true] ∉ newContexts selFirstTrue := by
  intro h
  have := h 0 (by norm_num)
  revert this
  decide

/-- In `100`, the windows `10` and `00` select positions `0` and `2`. -/
example : ![true, false, false] ∈ newContexts selFirstTrue := by
  intro i hi
  obtain rfl : i = 0 := by omega
  decide +revert

/-- A binary selection scheme with window `3`: the position of the first `true`, else `2`. -/
def selFirstTrue3 : (Fin 3 → Bool) → Fin 3 := fun W =>
  if W 0 = true then 0 else if W 1 = true then 1 else 2

/-- In `01000` the windows select positions `1`, `1` and `4`: the last selection is new, although
the first one is repeated. -/
example : ![false, true, false, false, false] ∈ newContexts selFirstTrue3 := by
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> decide +revert

/-- In `00010` the windows select positions `2`, `3` and `3`: the last selection is not new,
although the first one is not repeated. -/
example : ![false, false, false, true, false] ∉ newContexts selFirstTrue3 := by
  intro h
  have := h 1 (by norm_num)
  revert this
  decide

/-! ### Roots of unity and the embedding -/

theorem unitRoot_two : unitRoot 2 = -1 := by
  have h : (2 * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi := by push_cast; ring
  rw [unitRoot, h, Complex.exp_pi_mul_I]

theorem unitRoot_four : unitRoot 4 = Complex.I := by
  have h : (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 := by push_cast; ring
  apply Complex.ext
  · rw [unitRoot, h, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, Complex.I_re]
  · rw [unitRoot, h, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, Complex.I_im]

example : unitRoot 4 ≠ 1 := by
  rw [unitRoot_four]
  intro h
  have := congrArg Complex.re h
  simp at this

/-- For binary words of length `2`, `P(x₀ x₁) = x₁ r² + x₀ r = x₁ - x₀`. -/
theorem mykkeltveitPosition_two (x : Fin 2 → Fin 2) :
    mykkeltveitPosition x = ((x 1 : ℕ) : ℂ) - ((x 0 : ℕ) : ℂ) := by
  rw [mykkeltveitPosition, Fin.sum_univ_two, unitRoot_two]
  norm_num
  ring

example : mykkeltveitPosition (![1, 0] : Fin 2 → Fin 2) = -1 := by
  rw [mykkeltveitPosition_two]
  simp

example : mykkeltveitPosition (![0, 1] : Fin 2 → Fin 2) = 1 := by
  rw [mykkeltveitPosition_two]
  simp

example : mykkeltveitPosition (![1, 0] : Fin 2 → Fin 2) ≠ 1 := by
  rw [mykkeltveitPosition_two]
  norm_num

/-- For `w = 4`, `r = i` and the weight of `x₀` is `r¹ = i`. -/
example : mykkeltveitPosition (![1, 0, 0, 0] : Fin 4 → Fin 2) = Complex.I := by
  rw [mykkeltveitPosition, Fin.sum_univ_four, unitRoot_four]
  simp

example : mykkeltveitPosition (wordComplement (![1, 0] : Fin 2 → Fin 2)) =
    -mykkeltveitPosition (![1, 0] : Fin 2 → Fin 2) :=
  mykkeltveitPosition_wordComplement (by norm_num) _

example : (mykkeltveitPosition (wordComplement (![1, 0] : Fin 2 → Fin 2))).im =
    -(mykkeltveitPosition (![1, 0] : Fin 2 → Fin 2)).im :=
  mykkeltveitPosition_wordComplement_im (by norm_num) _

example : mykkeltveitPosition (wordComplement (![1, 1] : Fin 2 → Fin 2)) = 0 ↔
    mykkeltveitPosition (![1, 1] : Fin 2 → Fin 2) = 0 :=
  mykkeltveitPosition_wordComplement_eq_zero_iff (by norm_num) _

/-- At `w = 1`, complement does not in general negate the modified embedding. -/
example : mykkeltveitPosition (wordComplement (![0] : Fin 1 → Fin 2)) ≠
    -mykkeltveitPosition (![0] : Fin 1 → Fin 2) := by
  simp [mykkeltveitPosition, unitRoot, wordComplement, Complex.exp_two_pi_mul_I]

example (x : Fin 0 → Fin 0) :
    mykkeltveitPosition (wordComplement x) = -mykkeltveitPosition x := by simp

/-! ### Rotations and successors -/

example : rotateLeft (![0, 1, 2] : Fin 3 → Fin 3) = ![1, 2, 0] := by
  funext i
  fin_cases i <;> rfl

example : rotateLeft (![0, 1, 2] : Fin 3 → Fin 3) ≠ ![2, 0, 1] := by
  intro h
  have := congrFun h 0
  revert this
  decide

example : successor (![0, 1, 2] : Fin 3 → Fin 3) 2 = ![1, 2, 2] := by
  funext i
  fin_cases i <;> rfl

example : successor (![0, 1, 2] : Fin 3 → Fin 3) 2 ≠ ![1, 2, 0] := by
  intro h
  have := congrFun h 2
  revert this
  decide

/-- With the letter `1`, which differs from both `x₀` and `x₂`, the successor ends with `1`. -/
example : successor (![0, 1, 2] : Fin 3 → Fin 3) 1 = ![1, 2, 1] := by
  funext i
  fin_cases i <;> rfl

example : successor (![0, 1, 2] : Fin 3 → Fin 3) 1 ≠ ![1, 2, 2] := by
  intro h
  have := congrFun h 2
  revert this
  decide

/-! ### Alphabet complements -/

example : wordComplement (![0, 1, 2] : Fin 3 → Fin 3) = ![2, 1, 0] := by
  funext i
  fin_cases i <;> rfl

example (x : Fin 4 → Fin 3) : wordComplement (wordComplement x) = x := by
  simp

theorem arc_zero_one_one_two :
    IsDeBruijnArc (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) := by
  intro i hi
  fin_cases i
  · rfl
  · change 1 + 1 < 2 at hi
    omega

example : IsDeBruijnArc (wordComplement (![0, 1] : Fin 2 → Fin 3))
    (wordComplement (![1, 2] : Fin 2 → Fin 3)) :=
  IsDeBruijnArc.wordComplement arc_zero_one_one_two

/-! ### Mykkeltveit sets of binary words of length `2` -/

theorem rotateLeft_two (a b : Fin 2) : rotateLeft (![a, b] : Fin 2 → Fin 2) = ![b, a] := by
  funext i
  fin_cases i <;> rfl

theorem eq_vec_two (x : Fin 2 → Fin 2) : x = ![x 0, x 1] := by
  funext i
  fin_cases i <;> rfl

/-- The constant words `00` and `11` and the word `10`, which embeds at `-1`. -/
def M2 : Set (Fin 2 → Fin 2) := {x | x = ![0, 0] ∨ x = ![1, 1] ∨ x = ![1, 0]}

theorem const_orbit (a : Fin 2) {y : Fin 2 → Fin 2} (hy : y ∈ tupleRotationOrbit ![a, a]) :
    y = ![a, a] := by
  obtain ⟨m, rfl⟩ := hy
  have h : ∀ j : Fin 2, (![a, a] : Fin 2 → Fin 2) j = a := by
    intro j
    fin_cases j <;> rfl
  funext i
  simp only [Function.comp_apply, h]

theorem isMykkeltveitSet_M2 : IsMykkeltveitSet M2 := by
  constructor
  · intro x hx
    rw [eq_vec_two x] at hx ⊢
    rw [mykkeltveitPosition_two] at hx
    have hab : x 0 = x 1 := Fin.ext (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      exact_mod_cast (sub_eq_zero.1 hx).symm)
    rw [hab]
    refine ⟨![x 1, x 1], ⟨self_mem_tupleRotationOrbit _, ?_⟩, fun y hy => const_orbit _ hy.1⟩
    rcases Fin.exists_fin_two.1 ⟨x 1, rfl⟩ with h | h <;> rw [h] <;> simp [M2]
  · intro x hx
    rw [eq_vec_two x] at hx ⊢
    rw [rotateLeft_two, mykkeltveitPosition_two, mykkeltveitPosition_two]
    rw [mykkeltveitPosition_two] at hx
    generalize x 0 = a at hx ⊢
    generalize x 1 = b at hx ⊢
    fin_cases a <;> fin_cases b <;> simp_all [M2]

example : ¬ IsMykkeltveitSet {x : Fin 2 → Fin 2 | x = ![0, 0] ∨ x = ![1, 1] ∨ x = ![0, 1]} := by
  intro h
  have := (h.2 ![0, 1] (by rw [mykkeltveitPosition_two]; simp)).1 (Or.inr (Or.inr rfl))
  rw [mykkeltveitPosition_two, rotateLeft_two, mykkeltveitPosition_two] at this
  norm_num at this

example : ¬ IsMykkeltveitSet {x : Fin 2 → Fin 2 | x = ![1, 1] ∨ x = ![1, 0]} := by
  intro h
  obtain ⟨y, ⟨hy1, hy2⟩, -⟩ := h.1 ![0, 0] (by rw [mykkeltveitPosition_two]; simp)
  rw [const_orbit 0 hy1] at hy2
  revert hy2
  decide

end DomainsTest.Biology.ComputationalBiology.UniversalHittingSetSchemes
