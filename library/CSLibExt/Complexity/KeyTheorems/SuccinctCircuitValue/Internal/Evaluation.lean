/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs

/-!
# Values of the gates of a succinctly described circuit

An encoded circuit is well-formed if and only if every gate reads only earlier gates
(`wellFormedCircuit_iff`). In a succinctly described circuit with `n` inputs, the value of each gate
from `n` on is determined by its kind and the values of its predecessors (`gateBit_eq`), and the
last value is that of gate `2 ^ n - 1` (`getLast?_succEval`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open Cslib.Complexity.Classes

/-! ### References of a gate -/

/-- The gates that an encoded gate reads. -/
@[expose] def refs (g : SCVGate) : List ℕ :=
  if g.1 = 2 then if g.2.length = 1 then g.2 else []
  else if g.1 = 3 then g.2 else if g.1 = 4 then g.2 else []

private theorem gateInputs_acGateOfPair {n : ℕ} (g : SCVGate) :
    gateInputs (acGateOfPair (n := n) g) = refs g := by
  obtain ⟨k, l⟩ := g
  match k, l with
  | 0, [i] =>
    simp only [acGateOfPair]
    split <;> rfl
  | 0, [] | 0, _ :: _ :: _ | 1, [] | 1, [_] | 1, _ :: _ :: _ | 2, [] | 2, [_]
  | 2, _ :: _ :: _ | 3, _ | 4, _ => simp [acGateOfPair, gateInputs, refs]
  | k + 5, _ => simp [acGateOfPair, gateInputs, refs]

/-- An encoded circuit is well-formed if and only if each of its gates reads only earlier gates. -/
theorem wellFormedCircuit_iff {n : ℕ} {C : List SCVGate} :
    WellFormedCircuit (C.map (acGateOfPair (n := n))) ↔
      ∀ j g, C[j]? = some g → ∀ a ∈ refs g, a < j := by
  unfold WellFormedCircuit
  constructor
  · intro h j g hg a ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hg
    refine h j (by simpa using hj) a ?_
    rwa [List.getElem_map, gateInputs_acGateOfPair]
  · intro h j hj a ha
    rw [List.getElem_map, gateInputs_acGateOfPair] at ha
    exact h j _ (List.getElem?_eq_getElem (by simpa using hj)) a ha

/-! ### Values of the gates -/

/-- The value of a gate of kind `t` whose predecessors have the values `a` and `b`: kind `1` is a
conjunction, `2` a disjunction, `3` the negation of `a`, `4` is true and all others are false. -/
@[expose] def kindBit (t : ℕ) (a b : Bool) : Bool :=
  if t = 1 then a && b else if t = 2 then a || b else if t = 3 then !a else decide (t = 4)

/-- The value of gate `i`, given the list `vs` of the values of earlier gates: bit `i` of the input
if `i < n`, and otherwise the value for the kind of the gate and the values of its predecessors. -/
theorem succGateVal_eq (C : List SCVGate) (n : ℕ) (x vs : List Bool) (i : ℕ) :
    succGateVal C n x vs i = if i < n then x.getD i false else kindBit (succGateInfo C n i).1
      (vs.getD (succGateInfo C n i).2.1 false) (vs.getD (succGateInfo C n i).2.2 false) := by
  rw [succGateVal]
  obtain ⟨t, p, q⟩ := succGateInfo C n i
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [kindBit]
  | t + 6 => simp [kindBit]

variable (C : List SCVGate) (n : ℕ) (x : List Bool)

/-- The values of the first `m` gates of the circuit described by `C`. -/
@[expose] def firstValues (m : ℕ) : List Bool :=
  (List.range m).foldl (fun vs i => vs ++ [succGateVal C n x vs i]) []

/-- The value of gate `i` of the circuit described by `C`. -/
def gateBit (i : ℕ) : Bool := succGateVal C n x (firstValues C n x i) i

private theorem firstValues_succ (m : ℕ) :
    firstValues C n x (m + 1) = firstValues C n x m ++ [gateBit C n x m] := by
  simp [firstValues, gateBit, List.range_succ, List.foldl_append]

private theorem length_firstValues (m : ℕ) : (firstValues C n x m).length = m := by
  induction m <;> simp_all [firstValues, List.range_succ, List.foldl_append]

/-- For `i < m`, entry `i` of the values of the first `m` gates is the value of gate `i`. -/
theorem getD_firstValues {m i : ℕ} (hi : i < m) :
    (firstValues C n x m).getD i false = gateBit C n x i := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hl := length_firstValues C n x m
    rw [firstValues_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [List.getD_append _ _ _ _ (by omega), ih h]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl]
      simp

/-- The last value of a succinctly described circuit is the value of gate `2 ^ n - 1`. -/
theorem getLast?_succEval :
    (succEval C n x).getLast? = some (gateBit C n x (2 ^ n - 1)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos n)
  rw [show succEval C n x = firstValues C n x (2 ^ n) from rfl, hm, Nat.zero_add, firstValues_succ,
    List.getLast?_append]
  rfl

variable {C n x}

/-- If gate `i` is not an input and its predecessors are earlier gates, then its value is determined
by its kind and the values of its predecessors. -/
theorem gateBit_eq {i : ℕ} {g : ℕ × ℕ × ℕ} (hi : n ≤ i) (h : succGateInfo C n i = g)
    (hp : g.2.1 < i) (hq : g.2.2 < i) :
    gateBit C n x i = kindBit g.1 (gateBit C n x g.2.1) (gateBit C n x g.2.2) := by
  rw [← getD_firstValues C n x hp, ← getD_firstValues C n x hq, gateBit, succGateVal_eq,
    ite_eq_right (by omega), h]

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
