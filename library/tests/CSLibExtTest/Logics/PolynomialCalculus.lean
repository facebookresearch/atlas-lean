/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.PolynomialCalculus

open MvPolynomial Cslib.Logic.PolynomialCalculus

private abbrev P := MvPolynomial Bool ℚ
private noncomputable abbrev x : P := X true
private noncomputable abbrev y : P := X false

-- Boolean equations alone cannot refute: the all-false assignment is a common zero.
example : ¬ Refutable (∅ : Set P) :=
  fun h ↦ h.no_boolean_solution ⟨fun _ ↦ false, by simp⟩

-- An input gives `x`; the second line multiplies it by a different variable. The final line
-- can still use the first line even though the unused multiplication now separates the premises.
example : Refutable ({x, 1 - x} : Set P) := by
  let H : Set P := {x, 1 - x}
  have d₁ : Valid H [x] := Valid.snoc Valid.nil (Step.input (by simp [H]))
  have d₂ : Valid H [x, y * x] := Valid.snoc d₁ (Step.mulVar false (by simp))
  have d₃ : Valid H [x, y * x, 1 - x] := Valid.snoc d₂ (Step.input (by simp [H]))
  have h := Step.linear (H := H) (prev := [x, y * x, 1 - x])
    (p := x) (q := 1 - x) 1 1 (by simp) (by simp)
  exact ⟨[x, y * x, 1 - x], by simpa [H] using d₃.snoc h⟩

-- One premise can be cited twice. Repeated lines contribute twice to size, but not to degree.
example : Step (∅ : Set P) [x] (x + x) := by
  simpa using Step.linear (H := (∅ : Set P)) (prev := [x])
    (p := x) (q := x) 1 1 (by simp) (by simp)

example : monomialSize [x, x] = 2 := by simp [monomialSize, x, support_X]
example : degree [x, x] = 1 := by simp [degree, x, totalDegree_X]
example : degree [x ^ 2, x] = 2 := by simp [degree, x, totalDegree_X, totalDegree_X_pow]

-- The empty clause is falsified by every assignment; its polynomial is `1`.
example : ¬ Cslib.Logic.LegacyPL.CNFSat [[]] := by
  apply not_cnfSat_of_refutable (F := ℚ)
  let φ : Cslib.Logic.LegacyPL.CNF := [[]]
  have h : (1 : MvPolynomial ℕ ℚ) ∈ Set.range (φ.nullstellensatzEquations ℚ id) :=
    ⟨0, by simp [φ, Cslib.Logic.LegacyPL.CNF.nullstellensatzEquations,
      Cslib.Logic.LegacyPL.CNFClause.nullstellensatzPolynomial]⟩
  exact ⟨[], Valid.snoc Valid.nil (.input h)⟩

-- Complementarity pairs the two distinct variables; they cannot both be zero. In plain PC
-- the two equations do have a common zero, so the same example discriminates PC from PCR.
private abbrev T := MvPolynomial (Unit ⊕ Unit) ℚ
private noncomputable abbrev u : T := X (.inl ())
private noncomputable abbrev v : T := X (.inr ())

example : ¬ Refutable ({u, v} : Set T) := by
  intro h
  apply h.no_boolean_solution
  refine ⟨fun _ ↦ false, ?_⟩
  intro p hp
  rcases hp with rfl | hp
  · simp [u, bit]
  · obtain rfl : p = v := hp
    simp [v, bit]

example : PCRRefutable ({u, v} : Set T) := by
  let H := twinInputs ({u, v} : Set T)
  have d₁ : Valid H [u] := Valid.snoc Valid.nil (Step.input (Or.inl (by simp)))
  have d₂ : Valid H [u, v] := Valid.snoc d₁ (Step.input (Or.inl (by simp)))
  have d₃ : Valid H [u, v, u + v - 1] :=
    Valid.snoc d₂ (Step.input (Or.inr ⟨(), rfl⟩))
  have h₄ : Step H [u, v, u + v - 1] (u + v) := by
    simpa using Step.linear (H := H) (prev := [u, v, u + v - 1])
      (p := u) (q := v) 1 1 (by simp) (by simp)
  let prev := [u, v, u + v - 1, u + v]
  have h₅ : Step H prev 1 := by
    have eqn : C (1 : ℚ) * (u + v) + C (-1 : ℚ) * (u + v - 1) = (1 : T) := by
      simp only [map_one, map_neg, one_mul, neg_one_mul]
      abel
    rw [← eqn]
    exact Step.linear 1 (-1) (by simp [prev]) (by simp [prev])
  exact ⟨prev, (d₃.snoc h₄).snoc h₅⟩

-- A Boolean axiom is legal immediately, but `1` cannot infer itself before any line exists.
example : Step (∅ : Set P) [] (booleanAxiom ℚ false) := .boolean _
example : ¬ Step (∅ : Set P) [] 1 := by
  intro h
  have d : Valid (∅ : Set P) [1] := Valid.snoc Valid.nil h
  exact (show ¬ Refutable (∅ : Set P) from
    fun r ↦ r.no_boolean_solution ⟨fun _ ↦ false, by simp⟩) ⟨[], d⟩
