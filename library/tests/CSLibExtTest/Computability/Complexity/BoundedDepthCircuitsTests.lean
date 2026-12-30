/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BoundedDepthCircuits

/-!
# Tests for circuits of bounded size and depth

* No predicate has a circuit without gates.
* Negating a bit needs more than one gate, so the size bound of `HasACCircuit.not` is attained.
* The language of the bitstrings without a false bit is in `AC0`, by the closure rules.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Complexity.BoundedDepthCircuitsTests

open Cslib.Complexity.Classes

/-- No predicate has a circuit of size `0`. -/
theorem not_hasACCircuit_zero {n d : ℕ} (p : (Fin n → Bool) → Prop) : ¬ HasACCircuit 0 d p := by
  rintro ⟨C, h0, _, _, hs, _⟩
  exact h0 (List.length_eq_zero_iff.mp (Nat.le_zero.mp hs))

/-- One gate does not decide that the only input bit is false. -/
theorem not_hasACCircuit_one_not {d : ℕ} :
    ¬ HasACCircuit 1 d fun x : Fin 1 → Bool => ¬ x 0 = true := by
  rintro ⟨C, h0, hw, hm, hs, _, hC⟩
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp
    (le_antisymm hs (List.length_pos_iff.mpr h0))
  have hin : ∀ a ∈ gateInputs g, False := fun a ha => absurd (hw 0 (by simp) a ha) (by omega)
  have h1 := hC fun _ => true
  have h2 := hC fun _ => false
  cases g with
  | var i => simp [circuitEval, gateValue] at h1
  | const b => cases b <;> simp [circuitEval, gateValue] at h1 h2
  | notGate a => exact hin a (by simp [gateInputs])
  | andGate l =>
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr hin
    simp [circuitEval, gateValue] at h1
  | orGate l =>
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr hin
    simp [circuitEval, gateValue] at h2
  | modGate m l => exact hm (.modGate m l) (by simp)

/-- Two gates decide that the only input bit is false. -/
theorem hasACCircuit_two_not : HasACCircuit 2 1 fun x : Fin 1 → Bool => ¬ x 0 = true :=
  (HasACCircuit.var 0).not

/-- The language of the bitstrings without a false bit is in `AC0`. -/
theorem all_mem_AC0 : (fun x : List Bool => x.all id) ∈ AC0 := by
  rw [mem_AC0_iff_hasACCircuit]
  refine ⟨1, Polynomial.X + 1, fun n => ?_⟩
  simpa [List.all_eq_true, List.mem_ofFn] using
    HasACCircuit.forall_mem (t := (Finset.univ : Finset (Fin n))) fun i _ => HasACCircuit.var i

end CSLibExtTest.Computability.Complexity.BoundedDepthCircuitsTests
