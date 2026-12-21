/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyPatterns
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.AssignmentChildrenOrder

@[expose] public section

/-! # Exact binary wire format and ordered branches of lazy pattern enumeration -/

namespace Cslib.Complexity.ClosestLazyEnum

open Equiv Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch

set_option autoImplicit false

/- Immutable node prefix: binary degree, unary degree, canonical labels, and opaque context. -/
def context (k : ℕ) (leafCtx : List Bool) : List Bool :=
  delimit (encodeNat k) ++ delimit (cnt true k) ++ delimit (bitEncode (List.range k)) ++
    delimit leafCtx

/- One packed row followed by the live unary fuel, under the preserved prefix. -/
def wire {k : ℕ} (leafCtx : List Bool) (a : PatternNode k k) : List Bool :=
  context k leafCtx ++ delimit (bitEncode (packedSlots a.2)) ++ cnt true a.1

/- Empty slots are encoded by the exact marker `k`, including the degenerate degree zero. -/
theorem packedSlots_length {k : ℕ} (p : Partial k k) : (packedSlots p).length = k := by
  simp [packedSlots]

private theorem finRange_map_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Fin.val_zero]
    have he : (Fin.val : Fin (k + 1) → ℕ) ∘ Fin.succ = Nat.succ ∘ Fin.val := rfl
    rw [he, ← List.map_map, ih]

private theorem full_values (k : ℕ) :
    AssignmentChildren.supportValues (Equiv.sumComm (Fin k) (Fin k)) = List.range k := by
  unfold AssignmentChildren.supportValues
  have he : (fun v : Fin k => decide (Equiv.sumComm (Fin k) (Fin k) (Sum.inl v) ≠ Sum.inl v)) =
      fun _ => true := by funext v; simp
  simp only [he, List.filter_true, finRange_map_val]

private theorem full_choices {k : ℕ} (p : Partial k k) :
    realChoices p (Equiv.sumComm (Fin k) (Fin k)) = enumChoices p := by
  unfold realChoices enumChoices
  have he : (fun v : Fin k => decide (Equiv.sumComm (Fin k) (Fin k) (Sum.inl v) ≠ Sum.inl v)) =
      fun _ => true := by funext v; simp
  simp only [he, List.filter_true]

/- The actual enumeration order is literally slot-major `enumChoices`, including duplicates. -/
theorem children_eq {k : ℕ} (p : Partial k k) (leafCtx : List Bool) (f : ℕ) :
    AssignmentChildren.children (packedSlots p) k (List.range k) (context k leafCtx) f =
      ((enumChoices p).map fun z => (f, update p z.1 (some z.2))).map (wire leafCtx) := by
  rw [← full_values k, AssignmentChildren.children_packedSlots, full_choices]
  simp [wire, List.map_map, Function.comp_def]

/- A uniform bound on canonical packed words, independent of the path taken. -/
def slotsBound (k : ℕ) : ℕ := k * (2 * k.size + 1)

/- A uniform bound on the encoded length of each node with `fuel ≤ k`. -/
def payloadBound (k : ℕ) (leafCtx : List Bool) : ℕ :=
  (context k leafCtx).length + 2 * slotsBound k + 1 + k

/- A uniform bound on the framed child list. -/
def frameBound (k : ℕ) (leafCtx : List Bool) : ℕ :=
  (k * k) * (2 * payloadBound k leafCtx + 1)

/- The wire is uniformly bounded for all partial assignments, including duplicate labels. -/
theorem wire_length_le {k : ℕ} (leafCtx : List Bool) (a : PatternNode k k) (h : a.1 ≤ k) :
    (wire leafCtx a).length ≤ payloadBound k leafCtx := by
  have hw := packedSlots_bitLength_le a.2
  simp only [wire, payloadBound, slotsBound, List.length_append, length_delimit,
    List.length_replicate]
  omega

end Cslib.Complexity.ClosestLazyEnum
