/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OneRegisterCodeGenerationSharedLeafArcsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OneRegisterCodeGenerationSharedLeafArcs

open CodeGenerationOnAOneRegisterMachine (Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : OneRegisterCodeGenerationSharedLeafArcsInstance) :
    oneRegisterCodeGenerationSharedLeafArcsDec (bitEncode i) = true ↔
      WellFormed i ∧ OneRegisterCodeGenerationSharedLeafArcsFeasible i := by
  simp [oneRegisterCodeGenerationSharedLeafArcsDec, bitDecode_bitEncode]

open CodeGenerationOnAOneRegisterMachine (Instruction MachineState Step
  CodeGenerationOnAOneRegisterMachineFeasible)

/-- Vertex `0` with the single child `1` (a leaf); program bound `K`. -/
private abbrev edge (K : ℕ) : OneRegisterCodeGenerationSharedLeafArcsInstance := (2, [(0, 1)], K)

/-- Out-degrees in `edge K` are at most the two vertices. -/
private theorem ncard_le_two (K : ℕ) (v : Fin 2) : {u | (Graph (edge K)).Adj v u}.ncard ≤ 2 :=
  (Set.ncard_le_ncard (Set.subset_univ _)).trans (by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])

/-- `edge K` is well formed for positive `K`. -/
private theorem edge_parent_wellFormed (K : ℕ) (hK : 0 < K) :
    CodeGenerationOnAOneRegisterMachine.WellFormed (edge K) := by
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun v h => ?_, ncard_le_two K, hK⟩
  have harc : ∀ a b, (Graph (edge K)).Adj a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    simpa [Graph] using h
  have htrans : ∀ a b, Relation.TransGen (Graph (edge K)).Adj a b →
      (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩
  have := htrans v v h
  omega

/-- The states of the program LOAD 1, OP 0, STORE. -/
private def states (k : Fin 4) : MachineState 2 :=
  if k.1 = 0 then (none, {1}) else if k.1 = 1 then (some 1, {1})
  else if k.1 = 2 then (some 0, {1}) else (some 0, {0, 1})

/-- LOAD 1, OP 0, STORE computes the root `0` into memory in three instructions. -/
private theorem edge_three_feasible : CodeGenerationOnAOneRegisterMachineFeasible (edge 3) := by
  refine ⟨[.load 1, .op 0, .store], le_rfl, states, ?_, fun k => ?_, fun v hv => ?_⟩
  · refine Prod.ext rfl (Set.ext fun u => ?_)
    fin_cases u <;> simp [states, Graph]
  · fin_cases k
    · exact ⟨rfl, rfl⟩
    · exact ⟨1, rfl, by simp [Graph], by simp [Graph], rfl⟩
    · exact ⟨0, rfl, rfl⟩
  · fin_cases v
    · simp [states]
    · exact absurd (hv 0) (by simp [Graph])

/-- Steps from an empty register keep vertex `0` out of the register and out of memory. -/
private theorem step_from_empty (K : ℕ) (s s' : MachineState 2) (ins : Instruction 2)
    (h : Step (edge K) s ins s') (hr : s.1 = none) (hM : 0 ∉ s.2) :
    s'.1 ≠ some 0 ∧ 0 ∉ s'.2 := by
  obtain ⟨r, M⟩ := s
  cases ins with
  | load v =>
    obtain ⟨hv, rfl⟩ := h
    exact ⟨fun h0 => hM (by cases h0; exact hv), hM⟩
  | store => obtain ⟨u, hu, -⟩ := h; simp only at hr; rw [hr] at hu; cases hu
  | op v => obtain ⟨u, hu, -⟩ := h; simp only at hr; rw [hr] at hu; cases hu

/-- Steps from a register without `0` keep vertex `0` out of memory. -/
private theorem step_keeps_memory (K : ℕ) (s s' : MachineState 2) (ins : Instruction 2)
    (h : Step (edge K) s ins s') (hr : s.1 ≠ some 0) (hM : 0 ∉ s.2) : 0 ∉ s'.2 := by
  obtain ⟨r, M⟩ := s
  cases ins with
  | load v => obtain ⟨-, rfl⟩ := h; exact hM
  | store =>
    obtain ⟨u, rfl, rfl⟩ := h
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨fun h0 => hr (by rw [h0]), hM⟩
  | op v => obtain ⟨-, -, -, -, rfl⟩ := h; exact hM

/-- Vertex `0` needs LOAD, OP and STORE before it reaches memory, so two instructions do not
suffice. -/
private theorem edge_two_infeasible : ¬ CodeGenerationOnAOneRegisterMachineFeasible (edge 2) := by
  rintro ⟨p, hlen, s, h0, hstep, hroot⟩
  have inv : ∀ k (hk : k < p.length + 1), (k = 0 → (s ⟨k, hk⟩).1 = none) ∧
      (k ≤ 1 → (s ⟨k, hk⟩).1 ≠ some 0) ∧ (k ≤ 2 → 0 ∉ (s ⟨k, hk⟩).2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hs : s ⟨0, hk⟩ = s 0 := rfl
      rw [hs, h0]
      exact ⟨fun _ => rfl, fun _ => by simp, fun _ => by simp [Graph]⟩
    | succ k ih =>
      intro hk
      have hst := hstep ⟨k, by omega⟩
      have e1 : (⟨k, by omega⟩ : Fin p.length).castSucc = ⟨k, by omega⟩ := rfl
      have e2 : (⟨k, by omega⟩ : Fin p.length).succ = ⟨k + 1, hk⟩ := rfl
      rw [e1, e2] at hst
      obtain ⟨i0, i1, i2⟩ := ih (by omega)
      refine ⟨fun h => absurd h (by omega), fun hk1 => ?_, fun hk2 => ?_⟩
      · exact (step_from_empty 2 _ _ _ hst (i0 (by omega)) (i2 (by omega))).1
      · exact step_keeps_memory 2 _ _ _ hst (i1 (by omega)) (i2 (by omega))
  have := (inv p.length (by omega)).2.2 (by change p.length ≤ 2 at hlen; omega)
  exact this (hroot 0 (by simp [Graph]))

/-- No vertex of `edge K` has two parents, so the shared-vertex clause holds vacuously. -/
private theorem edge_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (edge K) := by
  refine ⟨edge_parent_wellFormed K hK, fun v hv => absurd hv ?_⟩
  have : {w | (Graph (edge K)).Adj w v} ⊆ {0} := fun w hw => by
    have : ((w : ℕ), (v : ℕ)) ∈ [(0, 1)] := hw
    simp only [List.mem_singleton, Prod.mk.injEq] at this
    exact Fin.ext this.1
  exact not_lt.mpr ((Set.ncard_le_ncard this).trans (by simp))

/-- The decision problem accepts the encoding of `edge 3`. -/
example : oneRegisterCodeGenerationSharedLeafArcsDec (bitEncode (edge 3)) = true := by
  simp [oneRegisterCodeGenerationSharedLeafArcsDec, bitDecode_bitEncode,
    edge_wellFormed 3 (by decide), OneRegisterCodeGenerationSharedLeafArcsFeasible,
    edge_three_feasible]

/-- It rejects the encoding of the well-formed instance `edge 2`. -/
example : WellFormed (edge 2) ∧
    oneRegisterCodeGenerationSharedLeafArcsDec (bitEncode (edge 2)) = false :=
  ⟨edge_wellFormed 2 (by decide), by
    simp [oneRegisterCodeGenerationSharedLeafArcsDec, bitDecode_bitEncode,
      OneRegisterCodeGenerationSharedLeafArcsFeasible, edge_two_infeasible]⟩

/-- Malformed: vertex `1` has the two parents `0` and `2` and an arc to `3`, which is not a
leaf. -/
example : ¬ WellFormed ((5, [(0, 1), (2, 1), (1, 3), (3, 4)], 9) :
    OneRegisterCodeGenerationSharedLeafArcsInstance) := by
  rintro ⟨-, h⟩
  have hpar : {w | (Graph ((5, [(0, 1), (2, 1), (1, 3), (3, 4)], 9) :
      OneRegisterCodeGenerationSharedLeafArcsInstance)).Adj w ⟨1, by decide⟩} =
        {⟨0, by decide⟩, ⟨2, by decide⟩} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases w <;> simp [Graph]
  refine h ⟨1, by decide⟩ ?_ ⟨3, by decide⟩ (by simp [Graph]) ⟨4, by decide⟩ (by simp [Graph])
  rw [hpar, Set.ncard_pair (by decide)]
  decide

/-- Malformed: the parent condition fails (a cycle `0 → 1 → 0`). -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 3) :
    OneRegisterCodeGenerationSharedLeafArcsInstance) :=
  fun h => h.1.2.2.1 0 (.tail (b := 1) (.single (by simp [Graph])) (by simp [Graph]))

/-- A lone continuation bit is a truncated instance encoding. -/
example : oneRegisterCodeGenerationSharedLeafArcsDec [true] = false := by
  have h : bitDecode (α := OneRegisterCodeGenerationSharedLeafArcsInstance) [true] = none := rfl
  simp [oneRegisterCodeGenerationSharedLeafArcsDec, h]

end MetaMathlibExt.Complexity.NPComplete.OneRegisterCodeGenerationSharedLeafArcs
