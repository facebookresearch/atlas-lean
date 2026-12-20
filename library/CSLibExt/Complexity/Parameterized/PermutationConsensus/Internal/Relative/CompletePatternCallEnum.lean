/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.CompletePatternCall

@[expose] public section

/-! # The complete pattern call as a lazy-enumeration leaf -/

namespace Cslib.Complexity.CompletePatternCall

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open CompletePatternCallContext (context)
open ClosestLazyEnum (CompleteLeaf Port portWord)

/- Physical positions of the lazy enumerator's four named port words. -/
def port : Port ↪ K where
  toFun
    | .marker => .marker
    | .unary => .degree
    | .leafCtx => .context
    | .slots => .row
  inj' i j h := by cases i <;> cases j <;> simp_all

/- Two redirectable return labels. -/
def exit : Bool ↪ Lab := ⟨.done, fun _ _ h => Lab.done.inj h⟩

/- Canonical complete-slot domain of the actual enum machine. -/
def Domain {n : ℕ} (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (k : ℕ) (ctx : List Bool) (row : List Nat) : Prop :=
  k ≤ 2 * rad ∧ ctx = context n k rad qs ∧
    ∃ xs : List (Fin k), xs.length = k ∧ xs.map Fin.val = row

/- Exact declarative predicate on complete raw slot words. -/
noncomputable def rawVerdict {n : ℕ} (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (b : Bool) (k : ℕ) (row : List Nat) : Bool :=
  open scoped Classical in
  decide (∃ xs : List (Fin k), xs.map Fin.val = row ∧ Accepts xs b rad qs)

private theorem fin_rows_inj {k : ℕ} {xs ys : List (Fin k)}
    (h : xs.map Fin.val = ys.map Fin.val) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Fin.ext h.1, ih h.2]

/- Agreement of the raw enum verdict with the exact typed leaf verdict. -/
theorem rawVerdict_fin {n k : ℕ} (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (b : Bool) (xs : List (Fin k)) :
    rawVerdict rad qs b k (xs.map Fin.val) = verdict xs b rad qs := by
  apply Bool.eq_iff_iff.mpr
  rw [verdict_iff]
  rw [show rawVerdict rad qs b k (xs.map Fin.val) = true ↔
    ∃ ys : List (Fin k), ys.map Fin.val = xs.map Fin.val ∧ Accepts ys b rad qs by
      simp [rawVerdict]]
  constructor
  · rintro ⟨ys, hy, h⟩
    exact fin_rows_inj hy ▸ h
  · exact fun h => ⟨xs, rfl, h⟩

/- An actual `ClosestLazyEnum.CompleteLeaf`, compatible with its canonical node wire format.
The program itself depends only on the block/swap mode, not on the semantic family or radius. -/
noncomputable def component {n : ℕ} (rad : ℕ) (qs : List (Equiv.Perm (Fin n)))
    (hqs : ∀ q ∈ qs, moveCount q ≤ 2 * rad) (b : Bool) : CompleteLeaf K Lab where
  port := port
  start := .parse .copy
  exit := exit
  initial := false
  prog := prog b
  halt_exit _ := rfl
  domain := Domain rad qs
  verdict k _ row := rawVerdict rad qs b k row
  cost k _ row := time b k rad qs (bitEncode row)
  layout k ctx row := boundary k ctx (bitEncode row)
  at_port k ctx row p := by cases p <;> rfl
  off_port k ctx row j h := by
    cases j with
    | context => exact False.elim (h .leafCtx rfl)
    | row => exact False.elim (h .slots rfl)
    | marker => exact False.elim (h .marker rfl)
    | degree => exact False.elim (h .unary rfl)
    | temp | parser | leaf | root | search => rfl
  runs k ctx row h := by
    obtain ⟨hk, rfl, xs, hLen, rfl⟩ := h
    rw [rawVerdict_fin]
    exact ⟨false, run xs hLen b rad qs hk hqs false⟩

end Cslib.Complexity.CompletePatternCall
