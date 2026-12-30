/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.LossyCode
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Tests for LossyCode

Check the smallest width, a two-bit instance with multiple solutions, the universal
quantifier over solutions, and consistency of the composition requirements.
-/

namespace CSLibExtTest.Computability.LossyCode

open Cslib.Complexity Cslib.Complexity.LossyCode
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- Drop the only bit, then recover a zero from no inputs. -/
private def oneBit : Instance := (([], []), ([(5, 0, 0)], [0]))

private theorem oneBit_valid : oneBit.Valid := by
  unfold Instance.Valid MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed
  decide

private theorem oneBit_solutions :
    oneBit.IsSolution [true] ∧ ¬oneBit.IsSolution [false] ∧ ¬oneBit.IsSolution [] := by
  unfold Instance.IsSolution
  decide

/-- With no input wire and no gate there is no wire numbered zero. -/
private theorem bad_wire : ¬ Instance.Valid (([], []), ([], [0])) := by
  unfold Instance.Valid MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed
  decide

/-- Keep the first bit, then repeat it. Both unequal pairs are solutions. -/
private def repeatBit : Instance := (([], [0]), ([], [0, 0]))

private theorem repeatBit_valid : repeatBit.Valid := by
  unfold Instance.Valid MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed
  decide

private theorem repeatBit_solutions :
    repeatBit.IsSolution [false, true] ∧ repeatBit.IsSolution [true, false] ∧
      ¬repeatBit.IsSolution [true, true] := by
  unfold Instance.IsSolution
  decide

/-- Returning the first bit gives the right answer on one solution but not the other. -/
private theorem not_reduces :
    ¬ Reduces (fun _ => false) (fun _ => repeatBit) (fun q => q.2.headD false) := by
  intro h
  have ha : lossyCode (bitEncode repeatBit) (bitEncode [true, false]) = true := by
    unfold lossyCode
    rw [decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode repeatBit) repeatBit_valid]
    exact ⟨[true, false], rfl, repeatBit_solutions.2.1⟩
  exact Bool.noConfusion ((h []).2 [true, false] ha)

private theorem univ_decides (B : List Bool × List Bool → Bool) : Decides Set.univ B := by
  refine ⟨fun s => ((bitDecode s).map B).getD false, Set.mem_univ _, ?_⟩
  intro q
  simp

private theorem univ_computes {α : Type} [BitstringEncoding α] (f : α → List Bool)
    (p : Polynomial ℕ) (hp : ∀ x, (f x).length ≤ p.eval (bitEncode x).length) :
    Computes Set.univ f := by
  let test := fun q : α × ℕ × Bool => decide ((f q.1)[q.2.1]? = some q.2.2)
  refine ⟨⟨p, hp⟩, fun s => ((bitDecode s).map test).getD false, Set.mem_univ _, ?_⟩
  intro x i b
  simp [test]

/-- The unrestricted class satisfies the closure conditions, including the polynomial bound
on the output of a composite. -/
private theorem univ_closed : Closed Set.univ := by
  have len (x y : List Bool) : (bitEncode (x, y)).length =
      (delimit (bitEncode x)).length + 3 * y.length := by
    change (delimit (bitEncode x) ++ bitEncode y).length = _
    rw [List.length_append, DenseSAT.Converter.length_bitEncode_list]
  refine ⟨?_, fun _ _ => univ_decides _, ?_, ?_, fun _ _ _ _ => univ_decides _,
    fun _ _ _ _ _ => univ_decides _⟩
  · intro w
    constructor <;> exact univ_computes _ (Polynomial.C w.length) (fun _ => by simp)
  · intro A _
    refine univ_computes _ Polynomial.X ?_
    rintro ⟨x, y⟩
    simp only [Polynomial.eval_X, len, List.length_take]
    omega
  · rintro f g ⟨⟨p, hp⟩, _⟩ ⟨⟨q, hq⟩, _⟩
    refine ⟨univ_computes _ (p.comp (Polynomial.X + Polynomial.C 3 * q)) ?_, univ_decides _⟩
    rintro ⟨x, y⟩
    refine (hp (x, g (x, y))).trans ?_
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    apply TM2Composition.eval_mono
    have h := hq (x, y)
    rw [len] at h
    rw [len, len]
    omega

private theorem univ_lossy (L : DecisionProblem) : L ∈ lossyIn Set.univ := by
  refine ⟨fun _ => oneBit, fun q => L q.1, (univ_closed.1 _).1, univ_decides _,
    ⟨fun _ => [], fun _ => [false], (univ_closed.1 _).2, (univ_closed.1 _).2, ?_⟩,
    fun _ => ⟨oneBit_valid, fun _ _ => rfl⟩⟩
  intro x z
  refine ⟨fun _ => rfl, ?_⟩
  intro hz
  have : z = [] := List.length_eq_zero_iff.mp hz
  subst z
  rfl

/-- With zero coins, the test for each answer sees exactly the empty word. -/
private theorem univ_zero_coins (L : DecisionProblem) : L ∈ ClassOperators.ZP Set.univ := by
  intro b
  obtain ⟨V, hV, hv⟩ := univ_decides (fun q => L q.1 == b)
  refine ⟨0, V, hV, ?_⟩
  intro x
  by_cases h : L x = b <;>
    simp [ClassOperators.acceptCount, ClassOperators.agreementCount_zero, hv, h]

end CSLibExtTest.Computability.LossyCode
