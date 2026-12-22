/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.MinimumCircuitSize
import Mathlib.Data.Fin.VecNotation

/-! Tests for `circuitComplexity` and the definitions it uses: the lexicographic order and truth
tables (zero inputs included), the gate counts on all inputs and on a support at their edge cases,
formulas and leaf size on small De Morgan circuits, and MCSP membership at arity zero. -/

namespace Cslib.CircuitComplexityWanted

open Cslib.Circuits

/-! ### Lexicographic order and truth tables -/

-- Coordinate zero varies slowest: the four assignments of two inputs, in order.
example : lexInput 2 0 = ![false, false] ∧ lexInput 2 1 = ![false, true] ∧
    lexInput 2 2 = ![true, false] ∧ lexInput 2 3 = ![true, true] := by
  decide

-- The truth table of `x₀ ∧ ¬x₁` lists its values at those assignments.
example : truthTable (fun x : Fin 2 → Bool => x 0 && !x 1) = ![false, false, true, false] := by
  decide

-- With zero inputs there is one assignment, and the truth table has one bit.
example (f : (Fin 0 → Bool) → Bool) :
    (circuitComplexity 0).truthTableEquiv f 0 = f Fin.elim0 := by
  rw [(circuitComplexity 0).truthTableEquiv_apply]
  exact congrArg f (Subsingleton.elim _ _)

-- Reading a table back as a function and listing that function's values returns the table.
example (t : Fin (2 ^ 3) → Bool) :
    truthTable ((circuitComplexity 3).truthTableEquiv.symm t) = t := by
  rw [← (circuitComplexity 3).truthTableEquiv_apply, Equiv.apply_symm_apply]

/-! ### Gate counts -/

/-- The one-gate circuit on no inputs whose output is the constant `true`. -/
private def constTrue : Circuit Boolean.signature 0 1 :=
  ⟨.gate .empty ⟨.const true, Fin.elim0⟩, fun _ => .gate 0⟩

/-- A circuit on no inputs has a gate: its output wire can be neither an input nor a gate
otherwise. -/
private theorem one_le_size (c : Circuit Boolean.signature 0 1) : 1 ≤ c.size := by
  rcases c.outputs 0 with i | j
  · exact i.elim0
  · exact j.pos

/-- With no inputs, the constant `true` needs exactly one gate. -/
private theorem complexity_const_true : (circuitComplexity 0).complexity (fun _ => true) = 1 := by
  obtain ⟨⟨c, -, hc⟩, hle⟩ := (circuitComplexity 0).complexity_spec fun _ => true
  exact le_antisymm (hle constTrue fun _ => rfl) (hc ▸ one_le_size c)

example : (circuitComplexity 0).complexity (fun _ => true) = 1 :=
  complexity_const_true

-- Reading an input costs no gate.
example : (circuitComplexity 1).complexity (fun x => x 0) = 0 :=
  Nat.le_zero.mp <| ((circuitComplexity 1).complexity_spec _).2
    (Circuit.wiring _ fun _ => 0) fun _ => rfl

-- Every circuit computes every function on the empty support, so with an input the count is
-- zero, and with no inputs it is one gate, which every circuit on no inputs has.
example (f : (Fin 1 → Bool) → Bool) : (circuitComplexity 1).complexityOn ∅ f = 0 :=
  Nat.le_zero.mp <| ((circuitComplexity 1).complexityOn_spec ∅ f).2
    (Circuit.wiring _ fun _ => 0) fun x hx => (Set.notMem_empty x hx).elim

example (f : (Fin 0 → Bool) → Bool) : (circuitComplexity 0).complexityOn ∅ f = 1 := by
  obtain ⟨⟨c, -, hc⟩, hle⟩ := (circuitComplexity 0).complexityOn_spec ∅ f
  exact le_antisymm (hle constTrue fun x hx => (Set.notMem_empty x hx).elim)
    (hc ▸ one_le_size c)

/-! ### Formulas and leaf size -/

/-- One AND gate reading the input `x₀` twice. -/
private def andSelf : Circuit Boolean.signature 1 1 :=
  ⟨.gate .empty ⟨.and, fun _ => .input 0⟩, fun _ => .gate 0⟩

/-- A NOT gate whose output both arguments of an AND gate read. -/
private def sharedNot : Circuit Boolean.signature 1 1 :=
  ⟨.gate (.gate .empty ⟨.not, fun _ => .input 0⟩) ⟨.and, fun _ => .gate 0⟩, fun _ => .gate 1⟩

-- The AND gate is used once, by the output, so the circuit is a formula; its two input leaves
-- are the same variable and count twice.
example : (circuitComplexity 1).formula andSelf ∧ leafSize andSelf = 2 := by
  rw [(circuitComplexity 1).formula_iff]
  unfold IsFormula
  decide

-- The shared NOT gate has fan-out two, so that circuit is not a formula.
example : ¬ (circuitComplexity 1).formula sharedNot := by
  rw [(circuitComplexity 1).formula_iff]
  unfold IsFormula
  decide

-- The leaf size of a formula counts its input leaves.
example (h : (circuitComplexity 1).formula andSelf) :
    (circuitComplexity 1).formulaLeafSize andSelf h = 2 := by
  rw [(circuitComplexity 1).formulaLeafSize_eq]
  decide

/-! ### MCSP at arity zero -/

-- The table of the constant `true` on no inputs, with gate count one, is in MCSP for the bound
-- one but not for the bound zero, and it is a no-instance of `Gap-MCSP[0, 0]`.
example (s : ℕ → ℕ) :
    (truthTable fun _ : Fin 0 → Bool => true, 1) ∈
        (minimumCircuitSizeProblems 0 s 0 0 le_rfl).1 ∧
      (truthTable fun _ : Fin 0 → Bool => true, 0) ∉
        (minimumCircuitSizeProblems 0 s 0 0 le_rfl).1 ∧
      truthTable (fun _ : Fin 0 → Bool => true) ∈
        (minimumCircuitSizeProblems 0 s 0 0 le_rfl).2.2.1.2 := by
  have key : (circuitComplexity 0).complexity
      ((circuitComplexity 0).truthTableEquiv.symm (truthTable fun _ => true)) = 1 := by
    rw [← (circuitComplexity 0).truthTableEquiv_apply, Equiv.symm_apply_apply]
    exact complexity_const_true
  refine ⟨?_, ?_, ?_⟩
  · change (circuitComplexity 0).complexity
      ((circuitComplexity 0).truthTableEquiv.symm (truthTable fun _ => true)) ≤ 1
    omega
  · change ¬ (circuitComplexity 0).complexity
      ((circuitComplexity 0).truthTableEquiv.symm (truthTable fun _ => true)) ≤ 0
    omega
  · change 0 < (circuitComplexity 0).complexity
      ((circuitComplexity 0).truthTableEquiv.symm (truthTable fun _ => true))
    omega

end Cslib.CircuitComplexityWanted
