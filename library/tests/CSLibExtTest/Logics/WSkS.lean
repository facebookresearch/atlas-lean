/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.WSkS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold

namespace Cslib.Logic.WSkS

/-! ## Evaluation -/

-- Two different successors in a row: the first applied is the first letter (append, not
-- prepend).
example : (Term.succ (1 : Fin 2) (.succ 0 .eps) : Term 2 0).eval Fin.elim0 = [0, 1] := rfl

-- A variable evaluates to its assigned word.
example : (Term.succ (0 : Fin 2) (.var 0) : Term 2 1).eval ![[1]] = [1, 0] := rfl

/-! ## Binders and free slots -/

-- A node binder shifts the free node variables: inside `∃ x`, the old free variable is
-- slot `1`.
example (w : Node 2) (U : Finset (Node 2)) :
    (Formula.exNode (.mem (.var 1) 0) : Formula 2 1 1).Realize ![w] ![U] ↔ w ∈ U := by
  simp [Formula.Realize, Term.eval]

-- A set binder shifts only the set variables: inside `∀ X`, the node variable is still
-- slot `0` and the old free set variable is slot `1`.
example (w : Node 2) (U : Finset (Node 2)) :
    (Formula.allSet (.mem (.var 0) 1) : Formula 2 1 1).Realize ![w] ![U] ↔ w ∈ U := by
  simp [Formula.Realize, Term.eval]

-- The same mixed binders in the strong interpretation.
example (w : Node 2) (U : Set (Node 2)) :
    (Formula.exSet (.exNode (.mem (.var 1) 1)) : Formula 2 1 1).RealizeStrong ![w] ![U] ↔
      w ∈ U := by
  simp [Formula.RealizeStrong, Term.eval]

/-! ## Prefix order -/

example : (Formula.le (.succ (0 : Fin 2) .eps) (.succ 1 (.succ 0 .eps)) :
    Formula 2 0 0).Realize Fin.elim0 Fin.elim0 := by
  simp [Formula.Realize, Term.eval]

example : ¬ (Formula.le (.succ (1 : Fin 2) .eps) (.succ 1 (.succ 0 .eps)) :
    Formula 2 0 0).Realize Fin.elim0 Fin.elim0 := by
  simp [Formula.Realize, Term.eval]

/-! ## Weak and strong interpretations differ -/

-- `∃ X, ∀ x, x ∈ X` at `k = 1`.
private def allInOne : Formula 1 0 0 := .exSet (.allNode (.mem (.var 0) 0))

-- In the strong interpretation the set of all words is a witness,
example : allInOne.RealizeStrong Fin.elim0 Fin.elim0 :=
  ⟨Set.univ, fun _ => Set.mem_univ _⟩

-- but no finite set contains words of every length.
example : ¬ allInOne.Realize Fin.elim0 Fin.elim0 := by
  rintro ⟨U, hU⟩
  have hmem : List.replicate (U.sup List.length + 1) (0 : Fin 1) ∈ U := hU _
  have hle : (List.replicate (U.sup List.length + 1) (0 : Fin 1)).length ≤ U.sup List.length :=
    Finset.le_sup (f := List.length) hmem
  rw [List.length_replicate] at hle
  omega

/-! ## Definability -/

-- The full relation on one finite set is definable, by the negation of falsity.
example : WSkSDefinable (Set.univ : Set (Fin 1 → Finset (Node 2))) :=
  ⟨.neg .bot, by ext A; simp [Formula.Realize]⟩

end Cslib.Logic.WSkS
