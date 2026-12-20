/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.SwapSerializability
public meta import CSLibExt.Databases.SwapSerializability

/-!
# Tests for swap serializability of occurrence histories

Boundary tests: repeated same-transaction values break the swap bridge without `Nodup`;
global-position labels are not swap-stable; raw repeated writes are natively serial but not
swap-serializable; labeling after erasure is not the identity. Positive: per-transaction
labels, and the strict 2PL transfer on a well-formed schedule whose reads repeat a value.
-/

@[expose] public section

namespace Cslib.Databases.SwapSerializabilityTests

open Cslib.Databases Cslib.Algorithms.Lean

/-- The history operation of transaction `i` with access `acc` on item `x`. -/
abbrev ro (i : Fin 2) (acc : Access) (x : Fin 2) : RawOp 2 (Fin 2) := ⟨i, acc, x⟩

/-- Labels from global positions (not per transaction), for the boundary test. -/
def globalLabel (h : List (RawOp 2 (Fin 2))) : List (Op 2 (Fin 2)) :=
  h.mapIdx fun i o => o.withStep i

/-- One-transaction schedules have no swaps. -/
private theorem noswap_test {s s' : List (Op 2 (Fin 2))} (hall : ∀ o ∈ s, o.txn = 0)
    (hpath : Relation.ReflTransGen AdjSwap s s') : s = s' := by
  revert hall
  induction hpath with
  | refl => intro; rfl
  | tail _ hstep ih =>
    intro hall
    revert ih
    obtain ⟨l, t, x, y, hswap⟩ := hstep
    intro ih
    have hab := ih hall
    rw [hab] at hall
    have hxb : x ∈ l ++ x :: y :: t := by simp
    have hyb : y ∈ l ++ x :: y :: t := by simp
    exact absurd ((hall x hxb).trans (hall y hyb).symm) hswap.1

/-- The occurrence labeling counts per transaction. -/
theorem label_counts_per_txn : label [ro 0 .read 0, ro 0 .read 0, ro 1 .write 0, ro 0 .write 1] =
    [⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩, ⟨1, 0, .write, 0⟩, ⟨0, 2, .write, 1⟩] := by
  decide

/-- Repeated same-transaction values: conflict-equivalent without `Nodup`, but not reachable by
swaps. -/
theorem conflictEquiv_not_swap_of_dup :
    let a : Op 2 (Fin 2) := ⟨0, 0, .read, 0⟩
    let b : Op 2 (Fin 2) := ⟨0, 0, .read, 1⟩
    ¬ [a, b, a, b].Nodup ∧ ConflictEquiv [a, b, a, b] [b, a, b, a] ∧
      ¬ Relation.ReflTransGen AdjSwap [a, b, a, b] [b, a, b, a] := by
  intro a b
  refine ⟨by decide, ⟨?_, ?_⟩, ?_⟩
  · decide
  · intro x y _
    have e1 : List.Sublist [x, y] [a, b, a, b] ↔
        (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
      constructor
      · intro h
        have hx : x ∈ [a, b, a, b] := h.subset (by simp)
        have hy : y ∈ [a, b, a, b] := h.subset (by simp)
        simp at hx hy
        exact ⟨by tauto, by tauto⟩
      · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide
    have e2 : List.Sublist [x, y] [b, a, b, a] ↔
        (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
      constructor
      · intro h
        have hx : x ∈ [b, a, b, a] := h.subset (by simp)
        have hy : y ∈ [b, a, b, a] := h.subset (by simp)
        simp at hx hy
        exact ⟨by tauto, by tauto⟩
      · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> decide
    rw [e1, e2]
  · intro hpath
    have hall : ∀ o ∈ [a, b, a, b], o.txn = 0 := by decide
    have heq := noswap_test hall hpath
    exact absurd heq (by decide)

/-- Global-position labels do not commute with swaps; occurrence labels do. -/
theorem globalLabel_not_swap_stable :
    let h := [ro 0 .read 0, ro 1 .read 1]
    let h' := [ro 1 .read 1, ro 0 .read 0]
    SwapStep RawOp.Swappable h h' ∧ ¬ (globalLabel h).Perm (globalLabel h') ∧
      ¬ Relation.ReflTransGen AdjSwap (globalLabel h) (globalLabel h') ∧
      AdjSwap (label h) (label h') := by
  intro h h'
  have hnoperm : ¬ (globalLabel h).Perm (globalLabel h') := by
    intro hperm
    have hmem : (⟨0, 0, .read, 0⟩ : Op 2 (Fin 2)) ∈ globalLabel h := by decide
    have hnot : (⟨0, 0, .read, 0⟩ : Op 2 (Fin 2)) ∉ globalLabel h' := by decide
    exact absurd (hperm.subset hmem) hnot
  refine ⟨?_, hnoperm, ?_, ?_⟩
  · refine SwapStep.swap [] [] _ _ ⟨by decide, by unfold RawOp.Conflicts; decide⟩
  · intro hpath
    exact absurd (conflictEquiv_of_reflTransGen_adjSwap hpath).1 hnoperm
  · have e1 : label h = [⟨0, 0, .read, 0⟩, ⟨1, 0, .read, 1⟩] := by decide
    have e2 : label h' = [⟨1, 0, .read, 1⟩, ⟨0, 0, .read, 0⟩] := by decide
    rw [e1, e2]
    exact SwapStep.swap [] [] _ _ ⟨by decide, by unfold Op.Conflicts; decide⟩

/-- Raw repeated writes: native seriality holds on the values, the occurrence history is not
swap-serializable, and its labeled precedence graph has the cycle `0 → 1 → 0`. The raw history
violates `Nodup`, a hypothesis of the native theorems such as `conflictSerializable_iff_isAcyclic`
but not of the `ConflictSerializable` predicate, which holds here. -/
theorem raw_dup_writes :
    let a : Op 2 (Fin 2) := ⟨0, 0, .write, 0⟩
    let b : Op 2 (Fin 2) := ⟨1, 0, .write, 0⟩
    IsSerial [a, b, a, b] ∧ ConflictSerializable [a, b, a, b] ∧
      HistoryPrecedenceEdge [a.erase, b.erase, a.erase, b.erase] 0 1 ∧
      HistoryPrecedenceEdge [a.erase, b.erase, a.erase, b.erase] 1 0 ∧
      ¬ SwapSerializable [a.erase, b.erase, a.erase, b.erase] := by
  intro a b
  have hser : IsSerial [a, b, a, b] := by decide
  have h01 : HistoryPrecedenceEdge [a.erase, b.erase, a.erase, b.erase] 0 1 :=
    ⟨0, 1, a.erase, b.erase, by decide, by decide, by decide, by decide, by decide,
      ⟨by decide, by decide, Or.inl (by decide)⟩⟩
  have h10 : HistoryPrecedenceEdge [a.erase, b.erase, a.erase, b.erase] 1 0 :=
    ⟨1, 2, b.erase, a.erase, by decide, by decide, by decide, by decide, by decide,
      ⟨by decide, by decide, Or.inl (by decide)⟩⟩
  refine ⟨hser, ⟨_, hser, ⟨List.Perm.refl _, fun _ _ _ => Iff.rfl⟩⟩, h01, h10, ?_⟩
  intro hss
  rw [swapSerializable_iff_isAcyclic] at hss
  apply hss
  refine ⟨[0, 1], (TopologicalSort.directedCycleIn_iff _ _ _).2
    ⟨by simp, by decide, ?_, ?_, by simp [precedenceGraph]⟩⟩
  · exact List.isChain_pair.mpr ((edge_precedenceGraph_label_iff _ _ _).mpr h01)
  · exact (edge_precedenceGraph_label_iff _ _ _).mpr h10

/-- Labeling after erasure does not recover arbitrary identifiers. -/
theorem label_map_erase_ne :
    let s : List (Op 2 (Fin 2)) := [⟨0, 5, .read, 0⟩]
    label (s.map Op.erase) ≠ s := by
  intro s
  decide

/-- Transaction `0` reads `x` twice with the same identifier, then `1` writes `x`. -/
def dupReads : List (Action 2 (Fin 2)) :=
  [.lock 0 0 .shared, .op ⟨0, 0, .read, 0⟩, .op ⟨0, 0, .read, 0⟩, .unlock 0 0,
    .lock 1 0 .exclusive, .op ⟨1, 0, .write, 0⟩, .unlock 1 0]

/-- `dupReads` is well formed, legal and strict two-phase, but its reads and writes repeat. -/
theorem dupReads_props :
    WellFormed dupReads ∧ Legal dupReads ∧ StrictTwoPhase dupReads ∧ ¬ (ops dupReads).Nodup := by
  decide

/-- The transfer applies through `WellFormed.1` (lock coverage); the native theorem does not. -/
theorem dupReads_swapSerializable : SwapSerializable ((ops dupReads).map Op.erase) :=
  StrictTwoPhase.swapSerializable_map_erase_ops dupReads_props.1.1 dupReads_props.2.1
    dupReads_props.2.2.1

/-- Relabeling `dupReads` gives transaction `0`'s two reads the identifiers `0` and `1`; the lock
actions are unchanged and use up no identifiers. -/
theorem relabel_dupReads : relabel dupReads =
    [.lock 0 0 .shared, .op ⟨0, 0, .read, 0⟩, .op ⟨0, 1, .read, 0⟩, .unlock 0 0,
      .lock 1 0 .exclusive, .op ⟨1, 0, .write, 0⟩, .unlock 1 0] := by
  decide

/-- Relabeling `dupReads` keeps lock coverage, legality, and the two-phase and strict two-phase
properties, through each of the four preservation lemmas. -/
theorem dupReads_relabel_props :
    LocksCover (relabel dupReads) ∧ Legal (relabel dupReads) ∧ TwoPhase (relabel dupReads) ∧
      StrictTwoPhase (relabel dupReads) :=
  ⟨(locksCover_relabel_iff _).mpr dupReads_props.1.1,
    (legal_relabel_iff _).mpr dupReads_props.2.1,
    (twoPhase_relabel_iff _).mpr dupReads_props.2.2.1.1,
    (strictTwoPhase_relabel_iff _).mpr dupReads_props.2.2.1⟩

/-- An interleaved history that is swap-serializable but not serial as written: one swap moves
the lone read of `1` past the second read of `0`. -/
theorem interleaved_swapSerializable_not_serial :
    let h := [ro 0 .read 0, ro 1 .read 1, ro 0 .read 0]
    SwapSerializable h ∧ ¬ IsSerialHistory h := by
  intro h
  have hswap : RawOp.Swappable (ro 1 .read 1) (ro 0 .read 0) :=
    ⟨by decide, by unfold RawOp.Conflicts; decide⟩
  have hstep : SwapStep RawOp.Swappable h [ro 0 .read 0, ro 0 .read 0, ro 1 .read 1] :=
    SwapStep.swap [ro 0 .read 0] [] _ _ hswap
  have hser : IsSerialHistory [ro 0 .read 0, ro 0 .read 0, ro 1 .read 1] := by
    have e : label [ro 0 .read 0, ro 0 .read 0, ro 1 .read 1] =
        [⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩, ⟨1, 0, .read, 1⟩] := by decide
    have hIs : IsSerial (label [ro 0 .read 0, ro 0 .read 0, ro 1 .read 1]) := by
      rw [e]; decide
    exact (isSerial_label_iff _).mp hIs
  have hnser : ¬ IsSerialHistory h := by
    intro hser'
    have h01 := hser' 0 1 (by decide)
    rcases h01 with h01 | h10
    · have hcon := h01 2 1 (ro 0 .read 0) (ro 1 .read 1)
        (by decide) (by decide) (by decide) (by decide)
      omega
    · have hcon := h10 1 0 (ro 1 .read 1) (ro 0 .read 0)
        (by decide) (by decide) (by decide) (by decide)
      omega
  exact ⟨⟨_, Relation.ReflTransGen.single hstep, hser⟩, hnser⟩

/-- The serial witness on `[w₁(x), r₀(x), r₁(y), r₀(x)]`: the history has the precedence edge
`1 → 0`, and stably sorting its labeling by the order `[1, 0]`, then erasing identifiers, puts
transaction `1` first and keeps both repeated reads of `0`, in order. -/
theorem serialize_witness :
    let h := [ro 1 .write 0, ro 0 .read 0, ro 1 .read 1, ro 0 .read 0]
    HistoryPrecedenceEdge h 1 0 ∧
      (serialize [1, 0] (label h)).map Op.erase =
        [ro 1 .write 0, ro 1 .read 1, ro 0 .read 0, ro 0 .read 0] := by
  intro h
  refine ⟨⟨0, 1, ro 1 .write 0, ro 0 .read 0, by decide, by decide, by decide, by decide,
    by decide, ⟨by decide, by decide, Or.inl (by decide)⟩⟩, ?_⟩
  have e : label h =
      [⟨1, 0, .write, 0⟩, ⟨0, 0, .read, 0⟩, ⟨1, 1, .read, 1⟩, ⟨0, 1, .read, 0⟩] := by
    decide
  rw [e]
  unfold serialize
  simp only [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_nil]
  have hCD : (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨1, 1, .read, 1⟩ ⟨0, 1, .read, 0⟩ := by decide
  have stepCD : List.orderedInsert
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨1, 1, .read, 1⟩ [⟨0, 1, .read, 0⟩] =
      [⟨1, 1, .read, 1⟩, ⟨0, 1, .read, 0⟩] :=
    List.orderedInsert_cons_of_le
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0]) [] hCD
  have hBD : (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨0, 0, .read, 0⟩ ⟨0, 1, .read, 0⟩ := by decide
  have stepBD : List.orderedInsert
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨0, 0, .read, 0⟩ [⟨0, 1, .read, 0⟩] =
      [⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩] :=
    List.orderedInsert_cons_of_le
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0]) [] hBD
  have hBC : ¬ (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨0, 0, .read, 0⟩ ⟨1, 1, .read, 1⟩ := by decide
  have stepBCD : List.orderedInsert
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨0, 0, .read, 0⟩ [⟨1, 1, .read, 1⟩, ⟨0, 1, .read, 0⟩] =
      [⟨1, 1, .read, 1⟩, ⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩] := by
    have h1 : List.orderedInsert
        (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
        ⟨0, 0, .read, 0⟩ [⟨1, 1, .read, 1⟩, ⟨0, 1, .read, 0⟩] =
        ⟨1, 1, .read, 1⟩ :: List.orderedInsert
          (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
          ⟨0, 0, .read, 0⟩ [⟨0, 1, .read, 0⟩] :=
      List.orderedInsert_of_not_le
        (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
        [⟨0, 1, .read, 0⟩] hBC
    rw [h1, stepBD]
  have hAC : (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨1, 0, .write, 0⟩ ⟨1, 1, .read, 1⟩ := by decide
  have stepACBD : List.orderedInsert
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      ⟨1, 0, .write, 0⟩ [⟨1, 1, .read, 1⟩, ⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩] =
      [⟨1, 0, .write, 0⟩, ⟨1, 1, .read, 1⟩, ⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩] :=
    List.orderedInsert_cons_of_le
      (fun a b : Op 2 (Fin 2) => List.idxOf a.txn [1, 0] ≤ List.idxOf b.txn [1, 0])
      [⟨0, 0, .read, 0⟩, ⟨0, 1, .read, 0⟩] hAC
  rw [stepCD, stepBCD, stepACBD]
  decide

end Cslib.Databases.SwapSerializabilityTests
