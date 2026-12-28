/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.LoopFreeSafety

/-! # Tests for safety by induction over loop-free paths -/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.LoopFreeSafety

open Cslib

-- Empty state space: vacuously safe for `Set.univ` and `∅`.
example :
    let T : LTS (Fin 0) Unit := ⟨fun s _ _ => s.elim0⟩
    T.IsPSafe Set.univ ∅ := by
  intro T
  apply LTS.isPSafe_iff_forall_finiteRun.mpr
  intro s _ _ _
  exact (s 0).elim0

-- On the empty state space, `loopFree_induction_decides_safety` terminates at `i = 0`
-- with no prior return and `returns 0 none ↔ T.IsPSafe Set.univ ∅`.
example :
    let T : LTS (Fin 0) Unit := ⟨fun s _ _ => s.elim0⟩
    let safeAt (i : ℕ) :=
      (¬ ∃ s, T.LoopFreePath s i ∧ s 0 ∈ (Set.univ : Set (Fin 0))) ∨
      (¬ ∃ s, T.LoopFreePath s i ∧ s i ∉ (∅ : Set (Fin 0)))
    let counterexample (i : ℕ) (s : ℕ → Fin 0) :=
      T.FiniteRun s i ∧ s 0 ∈ (Set.univ : Set (Fin 0)) ∧ s i ∉ (∅ : Set (Fin 0))
    let returns (i : ℕ) (result : Option (ℕ → Fin 0)) :=
      match result with
      | none => safeAt i
      | some s => ¬ safeAt i ∧ counterexample i s
    ∃ i ≤ Nat.card (Fin 0), i = 0 ∧ (∀ j < i, ¬ ∃ result, returns j result) ∧
      (∃ result, returns i result) ∧ (returns i none ↔ T.IsPSafe Set.univ ∅) := by
  intro T safeAt counterexample returns
  have h := LTS.loopFree_induction_decides_safety T (fun s => s.elim0) Set.univ ∅
  obtain ⟨i, hi, _, ⟨result, _⟩, hiff, _⟩ := h.2.1
  have hi0 : i = 0 := by simpa [Nat.card_fin] using hi
  refine ⟨i, hi, hi0, fun j hj => by omega, ?_, hiff⟩
  cases result with
  | none => exact ⟨none, Or.inl fun ⟨s, _, _⟩ => (s 0).elim0⟩
  | some s => exact (s 0).elim0

-- On a 3-state unsafe chain `0 → 1 → 2 → 2` with `I = {0}`, `P = {0, 1}`,
-- `loopFree_induction_decides_safety` returns `some s` at `i = 2`.
example :
    let T : LTS (Fin 3) Unit :=
      ⟨fun s _ t => (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 2)⟩
    let I : Set (Fin 3) := {0}
    let P : Set (Fin 3) := {0, 1}
    let safeAt (i : ℕ) :=
      (¬ ∃ s, T.LoopFreePath s i ∧ s 0 ∈ I) ∨ (¬ ∃ s, T.LoopFreePath s i ∧ s i ∉ P)
    let counterexample (i : ℕ) (s : ℕ → Fin 3) := T.FiniteRun s i ∧ s 0 ∈ I ∧ s i ∉ P
    let returns (i : ℕ) (result : Option (ℕ → Fin 3)) :=
      match result with
      | none => safeAt i
      | some s => ¬ safeAt i ∧ counterexample i s
    ∃ i ≤ 3, (∃ s, returns i (some s)) ∧ i = 2 := by
  intro T I P safeAt counterexample returns
  have htotal : Relator.LeftTotal T.UnlabelledTr := fun s =>
    match s with
    | ⟨0, _⟩ => ⟨1, (), Or.inl ⟨rfl, rfl⟩⟩
    | ⟨1, _⟩ => ⟨2, (), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | ⟨2, _⟩ => ⟨2, (), Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have h := LTS.loopFree_induction_decides_safety T htotal I P
  obtain ⟨i, hi, _, ⟨result, hres⟩, hiff, hopt⟩ := h.2.1
  have hi3 : i ≤ 3 := by simpa [Nat.card_fin] using hi
  let ce : ℕ → Fin 3 := fun | 0 => 0 | 1 => 1 | _ => 2
  have hce_run : T.FiniteRun ce 2 := by
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact ⟨(), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hce_bad : ¬ T.IsPSafe I P := by
    intro hsafe
    have hp := LTS.isPSafe_iff_forall_finiteRun.mp hsafe ce 2 (by simp [I, ce]) hce_run
    simp [P, ce] at hp
  cases result with
  | none => exact False.elim (hce_bad (hiff.mp hres))
  | some s =>
    have hle2 : i ≤ 2 := hopt s hres 2 ce ⟨hce_run, by simp [I, ce], by simp [P, ce]⟩
    have hge2 : 2 ≤ i := by
      have h0 : s 0 = 0 := by simpa [I] using hres.2.2.1
      have hbad : s i = 2 := by
        have hp : s i ∉ P := hres.2.2.2
        match hsi : s i with
        | ⟨0, _⟩ => simp [P, hsi] at hp
        | ⟨1, _⟩ => simp [P, hsi] at hp
        | ⟨2, _⟩ => rfl
      by_contra hlt
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans hbad)
      · obtain ⟨_, hstep⟩ := hres.2.1 0 (by decide)
        rw [h0, hbad] at hstep
        simp [T] at hstep
    exact ⟨i, hi3, ⟨s, hres⟩, by omega⟩

-- Axiom check: no custom axioms or sorry.
#print axioms Cslib.LTS.loopFree_induction_decides_safety

end CSLibExtTest.Foundations.Semantics.LTS.LoopFreeSafety
