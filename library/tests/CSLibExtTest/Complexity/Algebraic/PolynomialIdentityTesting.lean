/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.PolynomialIdentityTesting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the polynomial identity testing problems -/

namespace CSLibExtTest.Complexity.Algebraic.PolynomialIdentityTesting

open Cslib Cslib.Circuits Cslib.Complexity.Algebraic.PolynomialIdentityTesting

/-- The empty list of division-free gates in the variable `x`. -/
private abbrev start (I : Type) : Program (signature I (Fin 1)) 0 0 := .empty

/-- The empty list of gates with divisions in the variable `x`. -/
private abbrev divisionStart : Program (divisionSignature ℚ (Fin 1)) 0 0 := .empty

/-- Two input gates may carry the same variable: `x - x` with a separate gate for each `x`. -/
private def formula : DivisionFreeCircuit ℤ (Fin 1) where
  program := (((start ℤ).gate ⟨.var 0, fun i => i.elim0⟩).gate ⟨.var 0, fun i => i.elim0⟩).gate
    ⟨.sub, ![.gate 0, .gate 1]⟩
  outputs _ := .gate 2

/-- `x - x` reading one input gate twice. -/
private def shared : DivisionFreeCircuit ℤ (Fin 1) where
  program := ((start ℤ).gate ⟨.var 0, fun i => i.elim0⟩).gate ⟨.sub, ![.gate 0, .gate 0]⟩
  outputs _ := .gate 1

/-- `-5 * 3`, once with a multiplication gate for the constant. -/
private def constants : DivisionFreeCircuit ℤ (Fin 1) where
  program := ((start ℤ).gate ⟨.const 3, fun i => i.elim0⟩).gate ⟨.scale (-5), ![.gate 0]⟩
  outputs _ := .gate 1

/-! Input gates count as gates, repeated wires count twice, and constants are charged. -/

example : formula.size = 3 ∧ edgeCount formula = 2 ∧ integerBitSize formula = 3 := by
  decide +kernel

example : shared.size = 2 ∧ edgeCount shared = 2 ∧ fanOut shared (0 : Fin 2) = 2 := by decide +kernel

example : IsFormula formula ∧ ¬ IsFormula shared := by
  unfold IsFormula
  decide +kernel

/-- Two gates, two bits for `3` and three bits for `-5`. -/
example : constants.size = 2 ∧ edgeCount constants = 1 ∧ integerBitSize constants = 7 := by
  decide +kernel

example : rationalBits (-3 / 4) = 5 := by
  have h : (-3 / 4 : ℚ).num = -3 ∧ (-3 / 4 : ℚ).den = 4 := by norm_num
  rw [rationalBits, h.1, h.2]
  decide

/-! ### Polynomials -/

private theorem polynomial_formula : polynomial formula = 0 := by
  change MvPolynomial.X 0 - MvPolynomial.X 0 = _
  simp

private theorem polynomial_shared : polynomial shared = 0 := by
  change MvPolynomial.X 0 - MvPolynomial.X 0 = _
  simp

private theorem polynomial_constants : polynomial constants = MvPolynomial.C (-15) := by
  change MvPolynomial.C (-5) * MvPolynomial.C 3 = _
  rw [← map_mul]
  norm_num

example : formula ∈ ACIT ℤ (Fin 1) := polynomial_formula

example : shared ∈ ACIT ℤ (Fin 1) := polynomial_shared

example : constants ∉ ACIT ℤ (Fin 1) := by
  change polynomial constants ≠ 0
  simp [polynomial_constants]

example : ∃ d : Cslib.Complexity.Algebraic.ArithmeticCircuit ℤ (Fin 1) Unit,
    d.size = 2 ∧ ∀ α, d.evaluate α () = -15 := by
  obtain ⟨d, hd, h⟩ := exists_arithmeticCircuit_evaluate_eq constants
  exact ⟨d, hd, fun α => by simp [h, polynomial_constants]⟩

/-- `x * x - x` over the field with two elements. -/
private def frobenius : DivisionFreeCircuit (ZMod 2) (Fin 1) where
  program := (((start (ZMod 2)).gate ⟨.var 0, fun i => i.elim0⟩).gate
    ⟨.mul, ![.gate 0, .gate 0]⟩).gate ⟨.sub, ![.gate 1, .gate 0]⟩
  outputs _ := .gate 2

private theorem polynomial_frobenius :
    polynomial frobenius = MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 0 := rfl

private theorem eval_frobenius (α : Fin 1 → ZMod 2) :
    MvPolynomial.eval α (polynomial frobenius) = 0 := by
  rw [polynomial_frobenius]
  simp only [map_sub, map_mul, MvPolynomial.eval_X]
  generalize α 0 = r
  revert r
  decide

/-- Identity is identity of formal polynomials: a circuit vanishing at every point of a finite
field need not be a yes-instance. -/
private theorem polynomial_frobenius_ne_zero : polynomial frobenius ≠ 0 := by
  have h : (MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
      = MvPolynomial.X 0 * (MvPolynomial.X 0 - 1) := by ring
  rw [polynomial_frobenius, h]
  refine mul_ne_zero (MvPolynomial.X_ne_zero 0) fun h₁ => ?_
  simpa using congrArg (MvPolynomial.eval fun _ => 0) h₁

example : frobenius ∉ ACIT (ZMod 2) (Fin 1) := polynomial_frobenius_ne_zero

/-- A variable needs one gate, since every circuit has an output gate. -/
example : arithmeticCircuitComplexity Circuit.size (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ) =
    1 := by
  refine le_antisymm ((arithmeticCircuitComplexity_isLeast _ _).2
    ⟨⟨(start ℤ).gate ⟨.var 0, fun i => i.elim0⟩, fun _ => .gate 0⟩, fun _ => rfl, rfl⟩) ?_
  obtain ⟨c, -, hc⟩ := (arithmeticCircuitComplexity_isLeast Circuit.size
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ)).1
  rw [← hc]
  exact Nat.one_le_iff_ne_zero.mpr fun h => (h ▸ wireGate (c.outputs 0) : Fin 0).elim0

/-! ### Divisions -/

/-- `x / x`. -/
private def quotient : DivisionCircuit (Fin 1) where
  program := (divisionStart.gate ⟨.divisionFree (.var 0), fun i => i.elim0⟩).gate
    ⟨.div, ![.gate 0, .gate 0]⟩
  outputs _ := .gate 1

private theorem quotient_iff {K : Type*} [Field K] (constant : ℚ → K) (input : Fin 1 → K) :
    HasNonzeroDenominators constant input quotient ↔ input 0 ≠ 0 := by
  constructor
  · intro h
    exact h (1 : Fin 2) .refl (.gate (0 : Fin 2)) rfl
  · intro h
    change ∀ i : Fin 2, _
    rw [Fin.forall_fin_two]
    refine ⟨fun _ d hd => ?_, fun _ d hd => ?_⟩
    · cases hd
    · cases hd
      exact h

private theorem variableFunction_ne_zero : variableFunction (0 : Fin 1) ≠ 0 := by
  simp [variableFunction]

/-- `x / x` computes the polynomial `1`. -/
example : ComputesIntegerPolynomial quotient 1 := by
  rw [computesIntegerPolynomial_iff, quotient_iff]
  refine ⟨variableFunction_ne_zero, ?_⟩
  change variableFunction 0 / variableFunction 0 = _
  rw [div_self variableFunction_ne_zero, map_one]

/-- It is defined exactly at the nonzero integers. -/
example (α : Fin 1 → ℤ) : IsDefinedAt quotient α ↔ α 0 ≠ 0 := by
  rw [IsDefinedAt, quotient_iff, Int.cast_ne_zero]

/-- Dividing by zero in a gate that the output does not read is harmless. -/
private def unread : DivisionCircuit (Fin 1) where
  program := (divisionStart.gate ⟨.divisionFree (.const 0), fun i => i.elim0⟩).gate
    ⟨.div, ![.gate 0, .gate 0]⟩
  outputs _ := .gate 0

example (α : Fin 1 → ℤ) : IsDefinedAt unread α := by
  change ∀ i : Fin 2, _
  rw [Fin.forall_fin_two]
  refine ⟨fun _ d hd => ?_, fun hi => ?_⟩
  · cases hd
  · exfalso
    rcases Relation.ReflTransGen.cases_head hi with h | ⟨y, ⟨j, k, rfl, hk⟩, -⟩
    · exact absurd (congrArg wireGate h) (by decide)
    · revert j
      change ∀ j : Fin 2, _
      rw [Fin.forall_fin_two]
      refine ⟨fun k => k.elim0, fun k hk => ?_⟩
      revert k
      change ∀ k : Fin 2, _
      rw [Fin.forall_fin_two]
      exact ⟨fun hk => absurd (congrArg wireGate hk) (by decide),
        fun hk => absurd (congrArg wireGate hk) (by decide)⟩

/-! ### Symbolic determinants -/

example : (!![.inr 0, .inr 0; .inr 1, .inr 1] : Matrix (Fin 2) (Fin 2) (ℤ ⊕ Fin 2)) ∈ SDIT 2 := by
  simp [SDIT, symbolicMatrix, Matrix.det_fin_two]

example : (!![.inr 0] : Matrix (Fin 1) (Fin 1) (ℤ ⊕ Fin 1)) ∉ SDIT 1 := by
  simp [SDIT, symbolicMatrix]

/-! ### Black boxes and hitting sets -/

/-- Query the value at `1` and accept when it is zero. -/
private noncomputable def testAtOne : BlackBoxAlgorithm ℚ (Fin 1) :=
  .liftBind (.valueAt fun _ => 1) fun r => .pure ⟨decide (r = 0)⟩

private theorem runOn_testAtOne (f : MvPolynomial (Fin 1) ℚ) :
    runOn testAtOne f = decide (MvPolynomial.aeval (fun _ => (1 : ℚ)) f = 0) := rfl

example : runOn testAtOne (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = false ∧
    runOn testAtOne (0 : MvPolynomial (Fin 1) ℚ) = true := by
  constructor <;> simp [runOn_testAtOne]

example : IsHittingSet {MvPolynomial.X 0, (0 : MvPolynomial (Fin 1) ℚ)}
    {(fun _ => 1 : Fin 1 → ℚ)} := by
  rintro f (rfl | rfl) hf
  · exact ⟨_, rfl, by simp⟩
  · exact absurd rfl hf

/-- Over the field with two elements no set of points hits `x ^ 2 - x`. -/
example (H : Set (Fin 1 → ZMod 2)) : ¬ IsHittingSet {polynomial frobenius} H := by
  intro h
  obtain ⟨α, -, hα⟩ := h _ rfl polynomial_frobenius_ne_zero
  exact hα (by rw [MvPolynomial.aeval_eq_eval]; exact eval_frobenius α)

end CSLibExtTest.Complexity.Algebraic.PolynomialIdentityTesting
