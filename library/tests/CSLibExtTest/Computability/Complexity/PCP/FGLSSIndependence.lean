/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PCP.FGLSSIndependence

namespace Cslib.Complexity.PCP

private def repeated (_ : List Bool × List Bool) : List ℕ := [1, 4, 1]
private def checkOrder (input : List Bool × List Bool × List Bool) : Bool :=
  input.2.2 == [true, false, true]

-- There is one coin string. The proof [0,1] supplies its zero tail at position 4.
example : (fglssGraph repeated checkOrder [] 0).indepNum = 1 := by
  apply fglssGraph_indepNum_of_perfect_completeness (L := {[]}) (randomBits := fun _ => 0)
  · intro _ _
    exact ⟨fun i => [false, true].getD i false, fun _ => rfl⟩
  · exact Set.mem_singleton _

private def inconsistent (input : List Bool × List Bool × List Bool) : Bool :=
  input.2.2 == [true, false, false]

-- Position 1 cannot give opposite answers on its two occurrences.
example : (fglssGraph repeated inconsistent [] 2).indepNum = 0 := by
  obtain ⟨bits, h⟩ := (fglssGraph_indepNum repeated inconsistent [] 2).2
  rw [← h]
  cases hbit : bits[1]?.getD false <;>
    simp [acceptingCoins, inconsistent, repeated, hbit]

private def oneQuery (_ : List Bool × List Bool) : List ℕ := [0]
private def predict (input : List Bool × List Bool × List Bool) : Bool :=
  input.2.2 == input.2.1

-- One proof bit can predict exactly one of the two random strings.
private theorem predict_coins (x : List Bool) (proof : ℕ → Bool) :
    acceptingCoins oneQuery predict x 1 proof = {fun _ => proof 0} := by
  ext ρ
  simp only [acceptingCoins, oneQuery, predict, Set.mem_ofPred_eq, List.ofFn_succ,
    List.ofFn_zero, List.map_cons, List.map_nil, beq_iff_eq, List.cons.injEq, and_true,
    Set.mem_singleton_iff]
  exact ⟨fun h => funext fun i => (congrArg ρ (Subsingleton.elim i 0)).trans h.symm,
    fun h => (congrFun h 0).symm⟩

example : 2 * (fglssGraph oneQuery predict [] 1).indepNum ≤ 2 := by
  apply fglssGraph_indepNum_of_half_soundness (L := ∅) (randomBits := fun _ => 1)
  · intro y _ proof
    simp [predict_coins]
  · exact Set.notMem_empty _

example : (fglssGraph oneQuery predict [] 1).indepNum = 1 := by
  obtain ⟨P, ⟨⟨proof, rfl⟩, _⟩, h⟩ := fglssGraph_indepNum_eq_mul_max_probability
    (queries := oneQuery) (accepts := predict) (x := []) (r := 1)
  simpa [predict_coins] using h

end Cslib.Complexity.PCP
