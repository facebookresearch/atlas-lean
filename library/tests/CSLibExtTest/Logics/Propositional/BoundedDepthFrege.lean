/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Logics.Propositional.BoundedDepthFrege

/-! # Tests for the syntax and depth bounds of bounded-depth Frege proofs -/

namespace CSLibExtTest.BoundedDepthFrege

open MathlibExt.Logic.LKSoundness (PForm)
open Cslib.Logic.BoundedDepthFrege

private def p : PForm := .atom 0
private def q : PForm := .atom 1
private def r : PForm := .atom 2

-- Bounding the alternating layers is not the same as bounding the binary tree height.
example : logicalDepth (.conj (.conj p q) r) = 2 ∧ depth (.conj (.conj p q) r) = 1 := by decide
example : depth (.conj p (.neg (.disj q r))) = 2 := by decide
example : IsPKFormula (.conj p (.neg (.impl q r))) = false := by decide

private def f : PForm := .conj p (.disj q r)
private def goal : PForm := .disj (.neg f) f

-- Axiom, negation right, disjunction right. Every derived line uses its immediate predecessor.
private def excludedMiddle : PKProof goal where
  toTrace := {
    last := 2
    lines := Fin.cases ([f], [f]) (Fin.cases ([], [.neg f, f]) fun _ ↦ ([], [goal]))
    premises := Fin.cases [] fun i ↦ [⟨i.val, Nat.lt_succ_self _⟩] }
  cutFormula := fun _ ↦ none
  justified i := by
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · exact PKStep.ax f
    · exact PKStep.negR f [] [f]
    · have h : k = 0 := Subsingleton.elim _ _
      subst k
      exact PKStep.disjR (.neg f) f [] []
  formulaOk i := by
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun _ ↦ ?_) j) i
    · change ∀ a ∈ [f, f], IsPKFormula a = true
      simp [f, p, q, r, IsPKFormula]
    · change ∀ a ∈ [.neg f, f], IsPKFormula a = true
      simp [f, p, q, r, IsPKFormula]
    · change ∀ a ∈ [goal], IsPKFormula a = true
      simp [goal, f, p, q, r, IsPKFormula]
  concludes := rfl

example : excludedMiddle.IsCutDepth 0 := by simp [PKProof.IsCutDepth, excludedMiddle]
example : ¬ excludedMiddle.IsBoundedDepth 1 := by
  intro h
  have hm : goal ∈ (excludedMiddle.lines (Fin.last excludedMiddle.last)).1 ++
      (excludedMiddle.lines (Fin.last excludedMiddle.last)).2 := by
    rw [excludedMiddle.concludes]
    simp
  exact (by decide : ¬ depth goal ≤ 1) (h _ _ hm)

example : excludedMiddle.size = 33 := by decide

private def repeatedPremise : Trace Nat where
  last := 1
  lines := Fin.cases 0 fun _ ↦ 1
  premises := Fin.cases [] fun _ ↦ [⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩]

example : repeatedPremise.uses 0 = 2 := by decide

private def a : OrFormula := .atom 0
private def b : OrFormula := .atom 1

-- Negated OR becomes AND for depth in the NOT/OR presentation.
example : (OrFormula.disj [.neg (.disj [a, b]), a]).depth = 2 := by decide

-- Merging takes a union of disjuncts, not list concatenation with repetitions.
example : IsDisjunctUnion [a] [a] [a] := by simp [IsDisjunctUnion]
example : ¬ IsDisjunctUnion [a] [a] [a, a] := by simp [IsDisjunctUnion]

-- An OR gate may list its set of inputs in any order and with repetitions.
example : (OrFormula.disj [b, a, b]).IsDisjunctionOf [a, b] :=
  .inl ⟨_, rfl, fun _ ↦ by simp [or_comm, or_left_comm]⟩

-- The disjunction of one formula is the formula: merging contracts `a ∨ a` to `a`.
example (H : Set OrFormula) : OrStep H [.or₂ a a] a :=
  .merge (.inr rfl) (.inr rfl) (.inr rfl) (by simp [IsDisjunctUnion])

end CSLibExtTest.BoundedDepthFrege
