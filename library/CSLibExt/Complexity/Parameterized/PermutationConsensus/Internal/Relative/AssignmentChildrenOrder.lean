/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.AssignmentChildren
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestSlotWire

/-! # Assignment Children Order -/

@[expose] public section

namespace Cslib.Complexity.AssignmentChildren

open Equiv Equiv.Perm Function Turing
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (packedSlots Partial realChoices)

set_option autoImplicit false

variable {n k : ℕ}

/- The real support labels in precisely the order used by `realChoices`. -/
def supportValues (B : Perm (Fin n ⊕ Fin k)) : List ℕ :=
  ((List.finRange n).filter fun v => decide (B (Sum.inl v) ≠ Sum.inl v)).map Fin.val

private lemma rowsFrom_ofFn (row vs : List ℕ) (marker i : ℕ) (f : Fin k → ℕ) :
    rowsFrom row marker vs i (List.ofFn f) =
      (List.finRange k).flatMap (fun j => if f j = marker then atSlot row (i + j.val) vs else [])
        := by
  induction k generalizing i with
  | zero => simp [rowsFrom]
  | succ k ih =>
    rw [List.ofFn_succ, List.finRange_succ, rowsFrom, List.flatMap_cons, List.flatMap_map, ih]
    simp only [Fin.val_zero, Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro j _
    simp only [Fin.val_succ]
    rw [show i + (j.val+1) = (i+1) + j.val by omega]

lemma packedSlots_set (p : Partial n k) (i : Fin k) (v : Fin n) :
    (packedSlots p).set i.val v.val = packedSlots (update p i (some v)) := by
  unfold packedSlots
  apply List.ext_getElem (by simp)
  intro j hj hj'
  have h : j < k := by simpa only [List.length_set, List.length_ofFn] using hj
  let J : Fin k := ⟨j, h⟩
  rw [List.getElem_set]
  simp only [List.getElem_ofFn]
  change (if i.val = j then v.val else ((p J).map Fin.val).getD n) =
    (((update p i (some v)) J).map Fin.val).getD n
  rw [Function.update_apply]
  by_cases he : i.val = j
  · have hJ : J = i := Fin.ext he.symm
    simp [he, hJ]
  · have hJ : J ≠ i := fun e => he (congrArg Fin.val e.symm)
    simp [he, hJ]

private lemma flatMap_guard {α β : Type} (xs : List α) (p : α → Bool) (f : α → List β) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [h, ih]

private lemma product_map {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs ×ˢ ys).map (fun p => f p.1 p.2) = xs.flatMap (fun x => ys.map (f x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.product_cons, List.flatMap_cons, List.map_append, List.map_map, ih,
      Function.comp_def]

/- Exact slot-major `realChoices` conformance, as a list equality rather than just membership. -/
lemma rowsFrom_packedSlots (p : Partial n k) (B : Perm (Fin n ⊕ Fin k)) :
    rowsFrom (packedSlots p) n (supportValues B) 0 (packedSlots p) =
      (realChoices p B).map (fun z => packedSlots (update p z.1 (some z.2))) := by
  conv_lhs => arg 5; unfold packedSlots
  rw [rowsFrom_ofFn, realChoices, product_map _ _ (fun i v => packedSlots (update p i (some v))),
    flatMap_guard]
  apply List.flatMap_congr
  intro i _
  cases hi : p i with
  | none =>
    simp only [Option.map_none, Option.getD_none, ite_true, Option.isNone_none, Nat.zero_add]
    simp only [atSlot, supportValues, List.map_map, Function.comp_def, packedSlots_set]
  | some v =>
    simp [Nat.ne_of_lt v.isLt]

/- The exact contextual payloads that encode the ordered typed child list. -/
lemma children_packedSlots (p : Partial n k) (B : Perm (Fin n ⊕ Fin k)) (ctx : List Bool) (r : ℕ) :
    children (packedSlots p) n (supportValues B) ctx r =
      (realChoices p B).map (fun z => ctx ++ delimit (bitEncode (packedSlots (update p z.1 (some
        z.2)))) ++
        List.replicate r true) := by
  simp only [children, payloads, rowsFrom_packedSlots, List.map_map, Function.comp_def,
    ClosestShortChildren.payload, List.append_assoc, MetaMathlibExt.TM2Program.cnt]

/- The indexed machine realizes the exact ordered typed assignment branches. -/
theorem run_packedSlots (p : Partial n k) (B : Perm (Fin n ⊕ Fin k))
    (ctx o : List Bool) (r : ℕ) (v : Bool) :
    let I : Input := ⟨bitEncode (packedSlots p), bitEncode (supportValues B), bitEncode n, ctx, r⟩
    ∃ v', RunLe prog (clock (wireSize I) (packedSlots p).length (supportValues B).length)
      ⟨some start, v, initial I o⟩
      ⟨some .done, v', initial I (DepthFirst.frames ((realChoices p B).map (fun z =>
          ctx ++ delimit (bitEncode (packedSlots (update p z.1 (some z.2)))) ++ List.replicate r
            true)) ++ o)⟩ := by
  simpa only [children_packedSlots] using run (packedSlots p) (supportValues B) n r ctx o v

/- Uniform cubic majorant in the wire size. -/
lemma clock_le_cubic {W a b : ℕ} (ha : a ≤ W) (hb : b ≤ W) :
    clock W a b ≤ 270 * (W + 1)^3 := by
  have hP : W * (b + 1) * a ≤ (W + 1)^3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hQ : W * (a * b) ≤ (W + 1)^3 := by
    rw [pow_succ, pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hW : W + 1 ≤ (W+1)^3 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < W+1) (by decide : 1 ≤ 3))
  have h : clock W a b = 120 * (W * (b+1) * a) + 130 * (W * (a*b)) + 10 * (W+1) := by
    unfold clock
    ring
  rw [h]
  omega

end Cslib.Complexity.AssignmentChildren
