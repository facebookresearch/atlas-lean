/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.ArithmeticProofSystemsPfProvesIffPolyEq
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Tests for soundness and completeness of the proof system for arithmetic formulas

* Completeness: over `ℚ`, `(x + y) · z = z · y + z · x` is provable, with the left side stored
  with its leaves in the order `z, y, x`; over `ZMod 2`, `x + x = 0` is provable.
* Soundness: over `ℚ`, `x + x = 0` is not provable; over `ZMod 2`, `x · x = x` is not provable,
  although both sides have the same value at every element of `ZMod 2`.
* The hypothesis that the left side is a formula: the circuit `x ⊕ x`, whose gate reads one leaf
  twice, computes the polynomial of the formula `x + x`, and no proof relates the two.
* A corollary: provably equal formulas have equal values at every point.
-/

namespace CSLibExtTest.Logic.ArithmeticProofSystemsPfProvesIffPolyEq

open Cslib.Logic.ArithmeticProofSystems Cslib.Complexity.Algebraic PreCircuit MvPolynomial

section Polynomials

/-! ## Polynomials of small circuits -/

variable {𝔽 V : Type} [CommRing 𝔽]

/-- The polynomial computed at a gate. -/
private noncomputable def gatePoly (F : PreCircuit 𝔽 V) (i : Fin F.graph.size) :
    MvPolynomial V 𝔽 :=
  (F.graphOver (MvPolynomial V 𝔽)).evaluateNode
    (fun l => match F.label l with
      | .var x => X x
      | .const a => C a) i

/-- The polynomial that an operand of the gate `i` stands for. -/
private noncomputable def operandPoly (F : PreCircuit 𝔽 V) (i : Fin F.graph.size) :
    ArithmeticOperand Empty (Fin F.leaves) i.val → MvPolynomial V 𝔽
  | .constant e => e.elim
  | .input l => match F.label l with
    | .var x => X x
    | .const a => C a
  | .node k => gatePoly F (k.castLE i.isLt.le)

private theorem gatePoly_add (F : PreCircuit 𝔽 V) (i : Fin F.graph.size)
    {a b : ArithmeticOperand Empty (Fin F.leaves) i.val} (h : F.graph.gate i = .add a b) :
    gatePoly F i = operandPoly F i a + operandPoly F i b := by
  refine (ArithmeticCircuit.evaluateNode.eq_1 (F.graphOver (MvPolynomial V 𝔽)) _ i).trans ?_
  change (mapGate Empty.elim id id (F.graph.gate i)).evaluate _ _ = _
  rw [h]
  rcases a with e | _ | _ <;> rcases b with e' | _ | _ <;>
    first | exact e.elim | exact e'.elim | rfl

private theorem gatePoly_mul (F : PreCircuit 𝔽 V) (i : Fin F.graph.size)
    {a b : ArithmeticOperand Empty (Fin F.leaves) i.val} (h : F.graph.gate i = .mul a b) :
    gatePoly F i = operandPoly F i a * operandPoly F i b := by
  refine (ArithmeticCircuit.evaluateNode.eq_1 (F.graphOver (MvPolynomial V 𝔽)) _ i).trans ?_
  change (mapGate Empty.elim id id (F.graph.gate i)).evaluate _ _ = _
  rw [h]
  rcases a with e | _ | _ <;> rcases b with e' | _ | _ <;>
    first | exact e.elim | exact e'.elim | rfl

end Polynomials

/-! ## Distributivity over `ℚ`, with a renumbered left side -/

/-- `(x + y) · z` stored with its leaves in the order `z, y, x`. -/
private def lhs : PreCircuit ℚ (Fin 3) where
  leaves := 3
  label := ![.var 2, .var 1, .var 0]
  graph :=
    { size := 2
      gate := fun i => match i with
        | ⟨0, _⟩ => .add (.input 2) (.input 1)
        | ⟨1, _⟩ => .mul (.node ⟨0, Nat.one_pos⟩) (.input 0)
      output := fun _ => .node 1 }

/-- `z · y + z · x`. -/
private def rhs : PreCircuit ℚ (Fin 3) :=
  leaf (.var 2) * leaf (.var 1) + leaf (.var 2) * leaf (.var 0)

private theorem lhs_isFormula : lhs.IsFormula := by
  unfold IsFormula IsCircuit
  decide

private theorem rhs_isFormula : rhs.IsFormula := by
  unfold IsFormula IsCircuit
  decide

private theorem lhs_poly : lhs.poly = (X 0 + X 1) * X 2 := by
  have h0 := gatePoly_add lhs ⟨0, by decide⟩ rfl
  have h1 := gatePoly_mul lhs ⟨1, by decide⟩ rfl
  exact h1.trans (congrArg (· * X 2) h0)

private theorem rhs_poly : rhs.poly = X 2 * X 1 + X 2 * X 0 := by
  have h0 := gatePoly_mul rhs ⟨0, by decide⟩ rfl
  have h1 := gatePoly_mul rhs ⟨1, by decide⟩ rfl
  have h2 := gatePoly_add rhs ⟨2, by decide⟩ rfl
  exact h2.trans (congrArg₂ (· + ·) h0 h1)

example : PfProves lhs rhs := by
  rw [pfProves_iff_poly_eq lhs rhs lhs_isFormula rhs_isFormula, lhs_poly, rhs_poly]
  ring

/-! ## `x + x = 0` depends on the characteristic -/

/-- `x + x` over a field. -/
private def twoX (𝔽 : Type) : PreCircuit 𝔽 (Fin 1) := leaf (.var 0) + leaf (.var 0)

private theorem twoX_poly (𝔽 : Type) [CommRing 𝔽] : (twoX 𝔽).poly = X 0 + X 0 :=
  gatePoly_add (twoX 𝔽) ⟨0, Nat.one_pos⟩ rfl

private theorem zero_poly (𝔽 : Type) [CommRing 𝔽] :
    (leaf (.const 0) : PreCircuit 𝔽 (Fin 1)).poly = 0 :=
  C_0

example : PfProves (twoX (ZMod 2)) (leaf (.const 0)) := by
  rw [pfProves_iff_poly_eq, twoX_poly, zero_poly]
  · exact CharTwo.add_self_eq_zero _
  all_goals
    unfold IsFormula IsCircuit
    decide

example : ¬ PfProves (twoX ℚ) (leaf (.const 0)) := by
  rw [pfProves_iff_poly_eq, twoX_poly, zero_poly]
  · intro h
    have h1 := congrArg (eval fun _ => (1 : ℚ)) h
    norm_num at h1
  all_goals
    unfold IsFormula IsCircuit
    decide

/-! ## Equal functions, different polynomials -/

/-- `x · x` over `ZMod 2`. -/
private def sqX : PreCircuit (ZMod 2) (Fin 1) := leaf (.var 0) * leaf (.var 0)

private theorem sqX_poly : sqX.poly = X 0 * X 0 :=
  gatePoly_mul sqX ⟨0, Nat.one_pos⟩ rfl

private theorem x_poly : (leaf (.var 0) : PreCircuit (ZMod 2) (Fin 1)).poly = X 0 := rfl

example (v : Fin 1 → ZMod 2) : eval v sqX.poly = eval v (leaf (.var 0)).poly := by
  rw [sqX_poly, x_poly, map_mul, eval_X]
  generalize v 0 = a
  revert a
  decide

example : ¬ PfProves sqX (leaf (.var 0)) := by
  rw [pfProves_iff_poly_eq, sqX_poly, x_poly]
  · intro h
    have h1 := congrArg totalDegree h
    rw [← pow_two, totalDegree_X_pow, totalDegree_X] at h1
    exact absurd h1 (by decide)
  all_goals
    unfold IsFormula IsCircuit
    decide

/-! ## The left side must be a formula -/

/-- `x ⊕ x`: one leaf `x`, and an addition gate whose two operands both name it. -/
private def sharedX : PreCircuit ℚ (Fin 1) where
  leaves := 1
  label := fun _ => .var 0
  graph :=
    { size := 1
      gate := fun _ => .add (.input 0) (.input 0)
      output := fun _ => .node 0 }

example : sharedX.IsCircuit ∧ sharedX.poly = (twoX ℚ).poly ∧ ¬ PfProves sharedX (twoX ℚ) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · rw [twoX_poly]
    exact gatePoly_add sharedX ⟨0, Nat.one_pos⟩ rfl
  · rintro ⟨π, hπ, hlast⟩
    have h := (hπ.1 _ (List.mem_of_getLast? hlast)).1.2 (.inl ⟨0, Nat.one_pos⟩) (by decide)
    revert h
    decide

/-! ## Values of provably equal formulas -/

example {𝔽 V : Type} [Field 𝔽] {F G : PreCircuit 𝔽 V} (hF : F.IsFormula) (hG : G.IsFormula)
    (h : PfProves F G) (v : V → 𝔽) : eval v F.poly = eval v G.poly :=
  congrArg (eval v) ((pfProves_iff_poly_eq F G hF hG).1 h)

end CSLibExtTest.Logic.ArithmeticProofSystemsPfProvesIffPolyEq
