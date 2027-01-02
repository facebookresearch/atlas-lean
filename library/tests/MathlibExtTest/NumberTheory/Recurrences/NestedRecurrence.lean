/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.NestedRecurrence

/-! # Evaluation of nested recurrences on signed histories -/

open Cslib MetaMathlibExt.NestedRecurrence

-- At zero even a call to zero fails. A prescription bypasses that call.
example :
    let body : ℕ → FreeM Query ℤ := fun _ => FreeM.lift (.call 0)
    eval ∅ body 0 Fin.elim0 = none ∧
      eval (Finmap.singleton 0 (-4)) body 0 Fin.elim0 = some (-4) := by
  intro body
  exact ⟨rfl, eval_of_prescribed _ _ _ Finmap.lookup_singleton_eq⟩

-- An earlier negative result can be returned but cannot become an index in R(R(0)).
example :
    let past : Fin 1 → ℤ := fun _ => -1
    let twice : ℕ → FreeM Query ℤ := fun _ => do
      let j ← FreeM.lift (.call 0)
      FreeM.lift (.call j)
    answer past (.call 0) = some (-1) ∧ eval ∅ twice 1 past = none ∧
      eval ∅ twice 2 (fun i => if i.val = 0 then 1 else -4) = some (-4) := by
  exact ⟨rfl, rfl, rfl⟩

-- The parity branch and the returned zero both select the successful continuation.
example :
    let body : ℕ → FreeM Query ℤ := fun n =>
      if n % 2 = 0 then do
        let z ← FreeM.lift (.call 1)
        if z = 0 then pure (-7) else FreeM.lift (.call 2)
      else FreeM.lift (.call (-1))
    eval ∅ body 2 (fun _ => 0) = some (-7) ∧
      eval ∅ body 2 (fun _ => 1) = none := by
  exact ⟨rfl, rfl⟩

-- The call at index one fails even though the term at two is prescribed.
example :
    let body : ℕ → FreeM Query ℤ := fun n =>
      if n = 0 then pure 5 else FreeM.lift (.call 2)
    ¬ Calculable (Finmap.singleton 2 9) body := by
  intro body h
  obtain ⟨past, he⟩ := h 3
  have fail : prefixValues (Finmap.singleton 2 9) body 3 = none := by rfl
  rw [fail] at he
  contradiction

-- Prescribe a negative value at zero and copy it at every later index.
example : Calculable (Finmap.singleton 0 (-3)) (fun _ => FreeM.lift (.call 0)) := by
  rw [calculable_iff_existsUnique]
  have hnext (n : ℕ) (past : Fin (n + 1) → ℤ) :
      eval (Finmap.singleton 0 (-3)) (fun _ => FreeM.lift (.call 0)) (n + 1) past =
        some (past 0) := by
    have h : (Finmap.singleton (β := fun _ : ℕ => ℤ) 0 (-3)).lookup (n + 1) = none :=
      Finmap.lookup_eq_none.mpr (by simp)
    simp [eval, h, answer]
  refine ⟨fun _ => -3, ?_, ?_⟩
  · rintro (_ | n)
    · exact eval_of_prescribed _ _ _ Finmap.lookup_singleton_eq
    · exact hnext n _
  · intro g hg
    have hzero : g 0 = -3 := Option.some.inj ((hg 0).symm.trans
      (eval_of_prescribed _ _ _ Finmap.lookup_singleton_eq))
    funext n
    cases n with
    | zero => exact hzero
    | succ n => exact (Option.some.inj ((hg _).symm.trans (hnext n _))).trans hzero

-- At n = 3 the one-based residue of 2 modulo 2 is 2. The entry at zero is arbitrary.
example : eval (Finmap.singleton 0 9) (conwayHofstadterPlan 2) 3
    (fun i => if i.val = 0 then 9 else 1) = some 2 := by
  rfl
