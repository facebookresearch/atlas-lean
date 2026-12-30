/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.MemoryLogic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Insert

/-!
# Tests for monomodal memory logic

Checks of `Cslib.Modal.MemoryLogic`, with natural numbers as the countably infinite supply of
propositional letters, through its public equations and characterizations with an ordinary import:

* remembering the current world makes the known test true there, and the known test is false at
  every world of a memory model with empty memory;
* on the two-world model with the single edge `false → true`, `r◇k` fails at `false` while
  `◇rk` holds there, since remembering a world does not move the evaluation;
* `rk` is satisfiable and `k` is not;
* `□` is the abbreviation `¬◇¬`, true at a world when its argument holds at every successor;
* `∨` and `→` are the abbreviations `¬(¬φ ∧ ¬ψ)` and `¬(φ ∧ ¬ψ)`, with their usual truth conditions;
* on a basic modal formula, satisfaction in a memory model is satisfaction in its Kripke model.
-/

namespace Cslib.Modal.MemoryLogic

open MemoryModel

/-- The two-world Kripke model with the single edge `false → true` and no true letters. -/
private def edge : KripkeModel Bool ℕ :=
  ⟨⟨false⟩, fun a b => a = false ∧ b = true, fun _ _ => False⟩

-- Remembering the current world makes the known test true there, in every memory model.
example {World : Type} (M : MemoryModel World ℕ) (w : World) :
    Satisfies M w (.remember .known) := by
  simp

-- With empty memory the known test is false at every world.
example {World : Type} (M : KripkeModel World ℕ) (w : World) :
    ¬ Satisfies { toKripkeModel := M, memory := ∅ } w (.known : Formula ℕ) := by
  simp

-- `r◇k` fails at `false`: after remembering `false`, its only successor `true` is not remembered.
example : ¬ Satisfies { toKripkeModel := edge, memory := ∅ } false (.remember (.dia .known)) := by
  simp [edge]

-- `◇rk` holds at `false`: the successor `true` remembers itself.
example : Satisfies { toKripkeModel := edge, memory := ∅ } false (.dia (.remember .known)) := by
  simp [edge]

-- `rk` is satisfiable, at a world of the two-world model with empty memory.
example : Satisfiable.{0} (.remember .known : Formula ℕ) :=
  (satisfiable_iff _).2 ⟨Bool, edge, false, by simp⟩

-- `k` is not satisfiable: the memory starts empty.
example : ¬ Satisfiable.{0} (.known : Formula ℕ) := by
  rw [satisfiable_iff]
  rintro ⟨_, M, w, h⟩
  simp at h

-- `□φ` holds at a world exactly when `φ` holds at every successor, in the same memory model.
example {World : Type} (M : MemoryModel World ℕ) (w : World) (φ : Formula ℕ) :
    Satisfies M w φ.box ↔ ∀ v, M.rel w v → Satisfies M v φ := by
  simp [Formula.box_def]

-- `φ ∨ ψ` holds exactly when one of them holds, and `φ → ψ` when `φ` holding forces `ψ`.
example {World : Type} (M : MemoryModel World ℕ) (w : World) (φ ψ : Formula ℕ) :
    (Satisfies M w (φ.or ψ) ↔ Satisfies M w φ ∨ Satisfies M w ψ) ∧
      (Satisfies M w (φ.imp ψ) ↔ (Satisfies M w φ → Satisfies M w ψ)) := by
  simp only [Formula.or_def, Formula.imp_def, satisfies_neg, satisfies_and]
  tauto

/-- The basic modal formula read as a memory-logic formula: falsity is $\mathsf k \wedge
\neg\mathsf k$, an implication is the memory-logic implication and a box is the memory-logic box. -/
private def ofBasic : Cslib.Modal.Formula ℕ → Formula ℕ
  | .atom a => .atom a
  | .bot => .and .known (.neg .known)
  | .imp φ ψ => (ofBasic φ).imp (ofBasic ψ)
  | .box φ => (ofBasic φ).box

-- On a basic modal formula, satisfaction in a memory model is satisfaction in its Kripke model.
example {World : Type} (M : MemoryModel World ℕ) (w : World) (φ : Cslib.Modal.Formula ℕ) :
    Satisfies M w (ofBasic φ) ↔ M.toKripkeModel.Satisfies w φ := by
  induction φ generalizing w with
  | atom => simp [ofBasic]
  | bot => simp [ofBasic]
  | imp φ ψ ihφ ihψ =>
    simp only [ofBasic, Formula.imp_def, satisfies_neg, satisfies_and, KripkeModel.satisfies_imp,
      ihφ, ihψ]
    tauto
  | box φ ih =>
    simp only [ofBasic, Formula.box_def, satisfies_neg, satisfies_dia, KripkeModel.satisfies_box,
      ih]
    exact ⟨fun h v hv => Classical.byContradiction fun hn => h ⟨v, hv, hn⟩,
      fun h ⟨v, hv, hn⟩ => hn (h v hv)⟩

end Cslib.Modal.MemoryLogic
