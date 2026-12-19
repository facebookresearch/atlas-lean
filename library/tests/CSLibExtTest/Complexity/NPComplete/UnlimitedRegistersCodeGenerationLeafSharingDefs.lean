/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnlimitedRegistersCodeGenerationLeafSharingDefs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.UnlimitedRegistersCodeGenerationLeafSharing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open CodeGenerationWithUnlimitedRegisters (Graph IsLeaf Instruction Registers Step)

/-- The expression `v₂ = v₀ op v₁`: arcs `2 → 0` in `L` and `2 → 1` in `R`, bound `K`. -/
private abbrev tri (K : ℕ) : UnlimitedRegistersCodeGenerationLeafSharingInstance :=
  (3, [(2, 0, true), (2, 1, false)], K)

/-- A vertex `1` with a left operand `0` and no right operand, bound `5`. -/
private abbrev oneArc : UnlimitedRegistersCodeGenerationLeafSharingInstance := (2, [(1, 0, true)], 5)

example (i : UnlimitedRegistersCodeGenerationLeafSharingInstance) :
    unlimitedRegistersCodeGenerationLeafSharingDec (bitEncode i) = true ↔
      WellFormed i ∧ UnlimitedRegistersCodeGenerationLeafSharingFeasible i := by
  simp [unlimitedRegistersCodeGenerationLeafSharingDec, bitDecode_bitEncode]

/-- Every arc of `tri` leaves vertex `2` and enters `0` or `1`. -/
private theorem tri_adj (K : ℕ) (v u : Fin 3) (h : (Graph (tri K)).Adj v u) :
    (v : ℕ) = 2 ∧ (u : ℕ) ≠ 2 := by
  obtain ⟨b, hb⟩ := h
  have key : ∀ v u : Fin 3, ∀ b : Bool,
      ((v : ℕ), (u : ℕ), b) ∈ [((2 : ℕ), (0 : ℕ), true), (2, 1, false)] →
        (v : ℕ) = 2 ∧ (u : ℕ) ≠ 2 := by decide
  exact key v u b hb

/-- `0` and `1` are the leaves of `tri`. -/
private theorem tri_leaf (K : ℕ) (u : Fin 3) (hu : (u : ℕ) ≠ 2) : IsLeaf (tri K) u :=
  fun w h => hu (tri_adj K u w h).1

private theorem tri_parent (K : ℕ) (hK : 0 < K) :
    CodeGenerationWithUnlimitedRegisters.WellFormed (tri K) := by
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun v h => ?_, fun v => ?_,
    by dsimp only; decide, hK⟩
  · have key : ∀ a b, Relation.TransGen (Graph (tri K)).Adj a b →
        (a : ℕ) = 2 ∧ (b : ℕ) ≠ 2 := by
      intro a b h
      induction h with
      | single h => exact tri_adj K _ _ h
      | tail _ h ih => exact absurd (tri_adj K _ _ h).1 ih.2
    exact (key v v h).2 (key v v h).1
  · refine (Set.ncard_le_ncard (t := ({0, 1} : Set (Fin 3))) (fun u hu => ?_)).trans
      (Set.ncard_pair (by decide)).le
    have := (tri_adj K v u hu).2
    fin_cases u <;> simp_all

/-- In `tri` every vertex has at most one parent, so the leaf-sharing condition holds. -/
private theorem tri_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (tri K) := by
  refine ⟨tri_parent K hK, fun v hv => absurd hv (not_lt.mpr ?_)⟩
  refine (Set.ncard_le_ncard (t := ({2} : Set (Fin 3))) (fun w hw => ?_)).trans
    (Set.ncard_singleton _).le
  have := (tri_adj K w v hw).1
  fin_cases w <;> simp_all

/-- One instruction `r₀ ← r₀ op r₁` computes the root. -/
private theorem tri_feasible : UnlimitedRegistersCodeGenerationLeafSharingFeasible (tri 1) := by
  let s₀ : Registers 3 := fun r => if r = 0 then some 0 else if r = 1 then some 1 else none
  have hs₀ : ∀ r u, s₀ r = some u → (r = 0 ∧ (u : ℕ) = 0) ∨ (r = 1 ∧ (u : ℕ) = 1) := by
    intro r u h
    simp only [s₀] at h
    split_ifs at h <;> cases h <;> simp_all
  refine ⟨[Instruction.op 0 1], le_rfl,
    fun k => if (k : ℕ) = 0 then s₀ else Function.update s₀ 0 (some 2), ?_, ?_, ?_, ?_⟩
  · intro r u h
    apply tri_leaf
    have := hs₀ r u h
    omega
  · intro u hu
    have hu2 : (u : ℕ) ≠ 2 := fun h2 => hu 0 ⟨true, by simp [h2]⟩
    fin_cases u
    · exact ⟨0, rfl, fun r hr => by have := hs₀ r _ hr; simp at this; omega⟩
    · exact ⟨1, rfl, fun r hr => by have := hs₀ r _ hr; simp at this; omega⟩
    · exact absurd rfl hu2
  · intro k
    fin_cases k
    exact ⟨2, 0, 1, rfl, rfl, by decide, by decide, rfl⟩
  · intro v hv
    fin_cases v
    · exact absurd ⟨true, by decide⟩ (hv 2)
    · exact absurd ⟨false, by decide⟩ (hv 2)
    · exact ⟨1, 0, by simp⟩

/-- A vertex without a right operand is never computed: `r_a ← r_a op r_b` needs both
operands and a copy only moves a register's content, so the registers only ever hold the leaf
`0`, and the root `1` is never held. -/
private theorem oneArc_infeasible : ¬ UnlimitedRegistersCodeGenerationLeafSharingFeasible oneArc := by
  rintro ⟨p, -, s, h0, -, hstep, hroot⟩
  have inv : ∀ (k : ℕ) (hk : k < p.length + 1) r u, s ⟨k, hk⟩ r = some u → (u : ℕ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk r u h
      by_contra hne
      have hlt := u.isLt
      change _ < 2 at hlt
      have hu : (u : ℕ) = 1 := by omega
      exact h0 r u h ⟨0, by decide⟩ ⟨true, by simp [hu]⟩
    | succ k ih =>
      intro hk r u h
      have hs : Step oneArc (s ⟨k, by omega⟩) p[(⟨k, by omega⟩ : Fin p.length)] (s ⟨k + 1, hk⟩) :=
        hstep ⟨k, by omega⟩
      revert hs
      generalize p[(⟨k, by omega⟩ : Fin p.length)] = ins
      intro hs
      cases ins with
      | copy a b =>
        change s ⟨k + 1, hk⟩ = Function.update (s ⟨k, by omega⟩) a (s ⟨k, by omega⟩ b) at hs
        rw [hs] at h
        by_cases hra : r = a
        · subst hra; simp at h; exact ih (by omega) _ _ h
        · rw [Function.update_of_ne hra] at h; exact ih (by omega) _ _ h
      | op a b =>
        obtain ⟨_, _, _, -, -, -, hR, -⟩ := hs
        simp at hR
  obtain ⟨k, r, h⟩ := hroot ⟨1, by decide⟩ (by
    rintro w ⟨b, hb⟩
    simp at hb)
  exact absurd (inv k k.2 r _ h) (by decide)

/-- The decision problem accepts the encoding of `tri 1`. -/
example : unlimitedRegistersCodeGenerationLeafSharingDec (bitEncode (tri 1)) = true := by
  simp [unlimitedRegistersCodeGenerationLeafSharingDec, bitDecode_bitEncode,
    tri_wellFormed 1 (by decide), tri_feasible]

/-- It rejects the encoding of `oneArc`, which no program computes. -/
example : unlimitedRegistersCodeGenerationLeafSharingDec (bitEncode oneArc) = false := by
  simp [unlimitedRegistersCodeGenerationLeafSharingDec, bitDecode_bitEncode, oneArc_infeasible]

/-- The non-leaf `2` has the two parents `3` and `4`: allowed by the parent problem, not
here. -/
example : ¬ WellFormed ((5, [(2, 0, true), (2, 1, false), (3, 2, true), (3, 0, false),
    (4, 2, true), (4, 1, false)], 5) : UnlimitedRegistersCodeGenerationLeafSharingInstance) := by
  rintro ⟨-, h⟩
  refine h ⟨2, by decide⟩ ?_ ⟨0, by decide⟩ ⟨true, by decide⟩
  refine lt_of_lt_of_le ?_ (Set.ncard_le_ncard (s := ({⟨3, by decide⟩, ⟨4, by decide⟩} : Set (Fin 5)))
    (fun w hw => ?_))
  · rw [Set.ncard_pair (by decide)]; decide
  · rcases hw with rfl | rfl
    · exact ⟨true, by decide⟩
    · exact ⟨true, by decide⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed (tri 0) := fun h => absurd h.1.2.2.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : unlimitedRegistersCodeGenerationLeafSharingDec [true] = false := by
  have h : bitDecode (α := UnlimitedRegistersCodeGenerationLeafSharingInstance) [true] = none := rfl
  simp [unlimitedRegistersCodeGenerationLeafSharingDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnlimitedRegistersCodeGenerationLeafSharing
