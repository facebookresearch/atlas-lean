/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin.Named

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Named

open MetaMathlibExt.Complexity.KeyTheorems.Fagin
open NFO

-- A bound name becomes index `0`; a free name `y` under one binder becomes `1 + y`.
example : toFO [] (ex 3 (and (eq 3 5) (rel 1 [3, 5]))) =
    .exists (.and (.eq 0 6) (.rel 1 [0, 6])) := rfl

-- The inner binder shadows the outer one.
example : toFO [] (ex 0 (ex 0 (eq 0 0))) = .exists (.exists (.eq 0 0)) := rfl

example : toFO [7, 2] (eq 2 7) = .eq 1 0 := rfl

-- `upds` lets a later name win when names repeat.
example : upds (fun _ => 0) [4, 4] [1, 2] 4 = 2 := by decide

example : free (ex 0 (and (eq 0 1) (rel 2 [0, 3]))) = {1, 3} := by decide

-- Two distinct elements exist in a two-element domain, but not in a one-element one.
example (S : ℕ → List (Fin 2) → Prop) :
    Eval S (exs [0, 1] (not (eq 0 1))) (fun _ => 0) := by
  rw [eval_exs]
  exact ⟨[0, 1], rfl, by simp [Eval]⟩

example (S : ℕ → List (Fin 1) → Prop) :
    ¬ Eval S (exs [0, 1] (not (eq 0 1))) (fun _ => 0) := by
  simp [exs, Eval]

example (S : ℕ → List (Fin 3) → Prop) (ρ : ℕ → Fin 3) :
    Eval S (conj [tt, all 0 (eq 0 0), iff ff ff]) ρ := by
  simp [Eval]

example (S : ℕ → List (Fin 3) → Prop) (ρ : ℕ → Fin 3) : ¬ Eval S (disj [ff, not tt]) ρ := by
  simp [Eval]

/-- The two-vertex graph with the single edge `0 → 1`. -/
def edgeGraph : FaginGraph := (2, [false, true, false, false])

/-- The two-vertex graph without edges. -/
def emptyGraph : FaginGraph := (2, [false, false, false, false])

-- `∃ x y, E(x, y)` holds in the graph with an edge, through the compiled sentence.
example : faginESOSat edgeGraph (by decide) 0 (toFO [] (exs [0, 1] (rel 0 [0, 1]))) := by
  rw [faginESOSat_toFO]
  refine ⟨fun j => j.elim0, ?_⟩
  rw [eval_exs]
  exact ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], rfl, rfl⟩

example : ¬ faginESOSat emptyGraph (by decide) 0 (toFO [] (exs [0, 1] (rel 0 [0, 1]))) := by
  rw [faginESOSat_toFO]
  rintro ⟨_, h⟩
  rw [eval_exs] at h
  obtain ⟨v, hv, h⟩ := h
  match v, hv with
  | [a, b], _ =>
    simp only [upds_cons_cons, upds_nil, Eval, List.map_cons, List.map_nil, faginBase,
      Function.update_self] at h
    revert h
    rw [Function.update_of_ne (by decide)]
    fin_cases a <;> fin_cases b <;> exact Bool.false_ne_true

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests.Named
