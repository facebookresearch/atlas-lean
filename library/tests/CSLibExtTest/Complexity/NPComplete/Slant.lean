/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Slant
import CSLibExt.Complexity.NPComplete.Slant.Basic
import CSLibExt.Complexity.NPComplete.Slant.Hardness
import CSLibExt.Complexity.NPComplete.Slant.Membership
import CSLibExt.Complexity.NPComplete.Slant.Tables
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the NP-completeness of SLANT

The statement with its exact type, small accepted and rejected boards (one of them unsolvable only
because of the cycle rule), and uses of the public lemmas on fillings and on tables.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Slant

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-! ### The statement -/

example :
    slantDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L slantDec :=
  slant_npComplete

example : Cslib.Complexity.NPComplete slantDec :=
  ⟨slantDec_mem_NP, slantDec_npHard⟩

/-! ### Fillings -/

/-- Parallel diagonals form no cycle, on a board of any size. -/
private theorem isAcyclic_parallel (H W : ℕ) : (diagGraph H W fun _ _ => true).IsAcyclic :=
  isAcyclic_diagGraph (fun v => (v.1 - 1, v.2 - 1)) (fun v => v.1)
    (fun _ _ _ _ _ => Or.inr ⟨rfl, Nat.lt_succ_self _⟩) (fun _ _ _ _ h => by simp at h)

/-- An inner vertex between parallel diagonals has two of them. -/
example : ((diagGraph 2 2 fun _ _ => true).neighborSet (1, 1)).ncard = 2 := by
  simp [ncard_neighborSet_diagGraph]

/-- The upper right corner of the board has no diagonal in this filling. -/
example : ((diagGraph 2 2 fun _ _ => true).neighborSet (0, 2)).ncard = 0 := by
  simp [ncard_neighborSet_diagGraph]

/-- A filling whose four diagonals avoid the middle vertex of a `2 × 2` board has a cycle. -/
private theorem not_isAcyclic_diamond {d : ℕ → ℕ → Bool} (h₁ : d 0 0 = false) (h₂ : d 0 1 = true)
    (h₃ : d 1 0 = true) (h₄ : d 1 1 = false) : ¬ (diagGraph 2 2 d).IsAcyclic := by
  have a₁ : (diagGraph 2 2 d).Adj (0, 1) (1, 0) :=
    diagGraph_adj_iff.mpr ⟨0, by decide, 0, by decide, Or.inr ⟨h₁, Or.inl ⟨rfl, rfl⟩⟩⟩
  have a₂ : (diagGraph 2 2 d).Adj (1, 0) (2, 1) :=
    diagGraph_adj_iff.mpr ⟨1, by decide, 0, by decide, Or.inl ⟨h₃, Or.inl ⟨rfl, rfl⟩⟩⟩
  have a₃ : (diagGraph 2 2 d).Adj (2, 1) (1, 2) :=
    diagGraph_adj_iff.mpr ⟨1, by decide, 1, by decide, Or.inr ⟨h₄, Or.inr ⟨rfl, rfl⟩⟩⟩
  have a₄ : (diagGraph 2 2 d).Adj (1, 2) (0, 1) :=
    diagGraph_adj_iff.mpr ⟨0, by decide, 1, by decide, Or.inl ⟨h₂, Or.inr ⟨rfl, rfl⟩⟩⟩
  exact fun h => h (.cons a₁ (.cons a₂ (.cons a₃ (.cons a₄ .nil))))
    (by simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def])

/-! ### Boards -/

private theorem slantDec_bitEncode (i : SlantInstance) :
    slantDec (bitEncode i) = true ↔ WellFormed i ∧ SlantFeasible i := by
  simp [slantDec, bitDecode_bitEncode]

/-- One square without numbers is solvable. -/
example : slantDec (bitEncode ([[(false, 0), (false, 0)], [(false, 0), (false, 0)]] :
    SlantInstance)) = true := by
  refine (slantDec_bitEncode _).mpr ⟨by simp [WellFormed], fun _ _ => true,
    isAcyclic_parallel _ _, fun r hr c hc h => ?_⟩
  simp only [height, width, List.length_cons, List.length_nil, List.headD_cons] at hr hc
  interval_cases r <;> interval_cases c <;> simp [clue] at h

/-- The two upper corners of one square cannot both be ends of its diagonal. -/
example : slantDec (bitEncode ([[(true, 1), (true, 1)], [(false, 0), (false, 0)]] :
    SlantInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, slantDec_bitEncode]
  rintro ⟨-, d, -, hd⟩
  have h₁ := hd 0 (by simp) 0 (by simp) rfl
  have h₂ := hd 0 (by simp) 1 (by simp [width]) rfl
  simp only [height, width, clue, ncard_neighborSet_diagGraph] at h₁ h₂
  cases h : d 0 0 <;> simp [h] at h₁ h₂

/-- The number `0` in the middle of a `2 × 2` board can be met only by a cycle around it, so the
board is unsolvable. -/
example : slantDec (bitEncode ([[(false, 0), (false, 0), (false, 0)],
    [(false, 0), (true, 0), (false, 0)], [(false, 0), (false, 0), (false, 0)]] :
    SlantInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, slantDec_bitEncode]
  rintro ⟨-, d, ha, hd⟩
  have h := hd 1 (by simp [height]) 1 (by simp [width]) rfl
  simp only [height, width, clue, ncard_neighborSet_diagGraph] at h
  cases h₁ : d 0 0 <;> cases h₂ : d 0 1 <;> cases h₃ : d 1 0 <;> cases h₄ : d 1 1 <;>
    simp [h₁, h₂, h₃, h₄] at h
  exact not_isAcyclic_diamond h₁ h₂ h₃ h₄ ha

/-! ### Tables -/

/-- The entries of a table at the position given by a pair, with a value outside the table. -/
example : PolyRaw fun p : ℕ × ℕ => (([[1, 2], [3, 4]] : List (List ℕ)).getD p.1 []).getD p.2 0 :=
  Tables.polyRaw_getD (Tables.polyRaw_getD (PolyRaw.const _) PolyRaw.fst []) PolyRaw.snd 0

/-- Whether all numbers of a list are below a bound that is part of the input. -/
example : PolyRaw fun p : List ℕ × ℕ => p.1.all fun n => decide (n < p.2) :=
  Tables.polyRaw_all (p := fun p n => decide (n < p.2)) PolyRaw.fst
    (Tables.polyRaw_lt PolyRaw.snd (PolyRaw.comp PolyRaw.fst PolyRaw.snd))

/-- Parity as a test. -/
example : PolyRaw fun n : ℕ => decide (n % 2 = 0) :=
  Tables.polyRaw_eq (Tables.polyRaw_mod PolyRaw.id 2) (PolyRaw.const 0)

end MetaMathlibExt.Complexity.NPComplete.Slant
