/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logic.CTLStarModelChecking

/-!
# CTL* model checking by reduction to LTL

A branching model with three states: state `0` moves to `1` or to `2`, both of which loop, and the
proposition `p` holds exactly at `1`. The labels computed by the reduction are read off for
existential, universal, nested, Boolean and until formulas, with both answers for each quantifier.
The machines of the theorem are then run on this model.
-/

namespace CSLibExtTest.Logic.CTLStarModelChecking

open Cslib Cslib.CTLStar Cslib.CTLStarModelCheckingWanted

/-- State `0` branches to the looping states `1` and `2`; the proposition holds at `1` only. -/
def branch : Model 3 1 where
  transition s t := decide (s = 0 ∧ t ≠ 0 ∨ s ≠ 0 ∧ s = t)
  label s _ := decide (s = 1)

/-- The proposition of the model. -/
def p : StateFormula (Fin 1) := .atom 0

/-- `E X φ`. -/
def ex (φ : StateFormula (Fin 1)) : StateFormula (Fin 1) := .exists (.next (.state φ))

/-- `A X φ`. -/
def ax (φ : StateFormula (Fin 1)) : StateFormula (Fin 1) := .forall (.next (.state φ))

/-- `E (⊤ U φ)`. -/
def ef (φ : StateFormula (Fin 1)) : StateFormula (Fin 1) :=
  .exists (.until (.state .top) (.state φ))

/-- `A (⊤ U φ)`. -/
def af (φ : StateFormula (Fin 1)) : StateFormula (Fin 1) :=
  .forall (.until (.state .top) (.state φ))

/-- Satisfaction in the model. -/
abbrev Sat (φ : StateFormula (Fin 1)) (s : Fin 3) : Prop :=
  StateSat branch.lts (fun t a => branch.label t a = true) φ s

/-- The label that the reduction computes for a formula at a state. -/
abbrev computed (φ : StateFormula (Fin 1)) (s : Fin 3) : Bool :=
  evalLabels (valuation branch (reduce branch φ).rows s) (reduce branch φ).formula

theorem serial : CTL.Serial branch.lts := fun s =>
  ⟨(), if s = 0 then 1 else s, by revert s; decide⟩

/-- The run that moves from `s` to `t` and stays there. -/
def go (s t : Fin 3) (i : ℕ) : Fin 3 := if i = 0 then s else t

theorem go_run {s t : Fin 3} (h : branch.transition s t = true) :
    LTS.OmegaRun (lts := branch.lts) (go s t) := by
  intro i
  refine ⟨(), ?_⟩
  cases i with
  | zero => exact h
  | succ i =>
    have : ∀ s t : Fin 3, branch.transition s t = true → branch.transition t t = true := by decide
    exact this s t h

theorem sat_ex (φ : StateFormula (Fin 1)) (s : Fin 3) :
    Sat (ex φ) s ↔ ∃ t, branch.transition s t = true ∧ Sat φ t := by
  constructor
  · rintro ⟨run, rfl, h, h'⟩
    obtain ⟨_, h0⟩ := h 0
    exact ⟨run 1, h0, h'⟩
  · rintro ⟨t, h, h'⟩
    exact ⟨go s t, rfl, go_run h, h'⟩

theorem sat_ax (φ : StateFormula (Fin 1)) (s : Fin 3) :
    Sat (ax φ) s ↔ ∀ t, branch.transition s t = true → Sat φ t := by
  constructor
  · intro h t ht
    exact h (go s t) rfl (go_run ht)
  · rintro h run rfl hr
    obtain ⟨_, h0⟩ := hr 0
    exact h (run 1) h0

theorem sat_p (s : Fin 3) : Sat p s ↔ s = 1 := by
  change decide (s = 1) = true ↔ s = 1
  exact decide_eq_true_iff

/-- The theorem on this model: the computed label is the truth value of the formula. -/
theorem computed_iff (φ : StateFormula (Fin 1)) (s : Fin 3) : computed φ s = true ↔ Sat φ s := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := ctlstar_model_checking_wanted
  exact (h 3 1 branch φ serial).2.2.2.2.2.2.1 s

theorem computed_false {φ : StateFormula (Fin 1)} {s : Fin 3} (h : ¬ Sat φ s) :
    computed φ s = false := by
  rw [← Bool.not_eq_true, computed_iff]
  exact h

/-! ### One quantifier: the branching state separates `E X p` from `A X p` -/

example : computed (ex p) 0 = true :=
  (computed_iff _ _).2 ((sat_ex _ _).2 ⟨1, by decide, (sat_p 1).2 rfl⟩)

example : computed (ax p) 0 = false :=
  computed_false fun h => absurd ((sat_p 2).1 ((sat_ax _ _).1 h 2 (by decide))) (by decide)

example : computed (ex p) 2 = false := computed_false fun h => by
  obtain ⟨t, h1, h2⟩ := (sat_ex _ _).1 h
  rw [sat_p] at h2
  subst h2
  exact absurd h1 (by decide)

/-! ### Nested quantifiers: the outer query uses the fresh label of the inner one -/

theorem sat_ax_one : Sat (ax p) 1 := (sat_ax _ _).2 fun t ht => (sat_p t).2 (by
  revert t
  decide)

theorem nested : computed (ex (ax p)) 0 = true :=
  (computed_iff _ _).2 ((sat_ex _ _).2 ⟨1, by decide, sat_ax_one⟩)

example : computed (ax (ax p)) 0 = false := computed_false fun h =>
  absurd ((sat_p 2).1 ((sat_ax _ _).1 ((sat_ax _ _).1 h 2 (by decide)) 2 (by decide))) (by decide)

/-! ### Boolean connectives -/

example : computed (.and (ex p) (.not (ax p))) 0 = true :=
  (computed_iff _ _).2 ⟨(sat_ex _ _).2 ⟨1, by decide, (sat_p 1).2 rfl⟩, fun h =>
    absurd ((sat_p 2).1 ((sat_ax _ _).1 h 2 (by decide))) (by decide)⟩

/-! ### Until formulas -/

example : computed (ef p) 0 = true :=
  (computed_iff _ _).2 ⟨go 0 1, rfl, go_run (by decide), 1, (sat_p 1).2 rfl, fun _ _ => trivial⟩

example : computed (af p) 0 = false := computed_false fun h => by
  obtain ⟨i, h1, -⟩ := h (go 0 2) rfl (go_run (by decide))
  have h2 : go 0 2 (0 + i) = 1 := (sat_p _).1 h1
  unfold go at h2
  split at h2 <;> exact absurd h2 (by decide)

/-! ### The machines -/

/-- The checking machine answers with the negation of the recorded label. -/
theorem checker_output : ∃ P : Machine, ∀ (n k : ℕ) (M : Model n k) (φ : StateFormula (Fin k)),
    CTL.Serial M.lts → ∀ (i : Fin (reduce M φ).queries.length) (s : Fin n), ∃ t,
      Runs P (codeCheck M ((reduce M φ).rows.take i.val) ((reduce M φ).queries.get i) s)
        [!((reduce M φ).rows.getD i.val []).getD s.val false] t := by
  obtain ⟨P, _, _, _, _, _, _, h⟩ := ctlstar_model_checking_wanted
  refine ⟨P, fun n k M φ hM i s => ?_⟩
  obtain ⟨-, -, -, -, -, h1, -, _, t, -, h2, -⟩ := h n k M φ hM
  refine ⟨t i s, ?_⟩
  have h3 := (h2 i s).1
  rwa [(h1 i).2.2 s, existsB, Bool.not_not]

/-- `E X A X p` makes two queries, and the second one uses the fresh label of the first. -/
theorem nested_queries : (reduce branch (ex (ax p))).queries =
    [.not (.next (.atom (.inl 0))), .next (.not (.atom (.inr 0)))] := rfl

/-- On the second query for `E X A X p` at the branching state, the machine rejects the universal
check of the negated path. -/
example : ∃ (P : Machine) (t : ℕ), Runs P
    (codeCheck branch ((reduce branch (ex (ax p))).rows.take 1) (.next (.not (.atom (.inr 0)))) 0)
    [false] t := by
  obtain ⟨P, h⟩ := checker_output
  obtain ⟨t, ht⟩ := h 3 1 branch (ex (ax p)) serial ⟨1, by rw [nested_queries]; decide⟩ 0
  have h1 : ((reduce branch (ex (ax p))).rows.getD 1 []).getD 0 false = true := nested
  refine ⟨P, t, ?_⟩
  change Runs P _ [!((reduce branch (ex (ax p))).rows.getD 1 []).getD 0 false] t at ht
  rw [h1] at ht
  exact ht

/-- One machine reduces every formula on every total model, in time polynomial in the model. -/
theorem reducer_time : ∃ (P : Machine) (C d e : ℕ), ∀ (n k : ℕ) (M : Model n k)
    (φ : StateFormula (Fin k)), CTL.Serial M.lts → ∃ t,
      Runs P (codeModel M ++ codeState φ) (codeOutput M (reduce M φ)) t ∧
        t ≤ C * ((codeModel M).length + 1) ^ d * 2 ^ (e * stateSize φ) := by
  obtain ⟨_, P, C, d, e, _, _, h⟩ := ctlstar_model_checking_wanted
  refine ⟨P, C, d, e, fun n k M φ hM => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, t, _, h1, -, -, h2⟩ := h n k M φ hM
  exact ⟨t, h1, h2⟩

/-- For `E X A X p` on the branching model, the tables take `18` bits and the formula `7` nodes. -/
example : ∃ (P : Machine) (C d e t : ℕ),
    Runs P (codeModel branch ++ codeState (ex (ax p)))
      (codeOutput branch (reduce branch (ex (ax p)))) t ∧ t ≤ C * 19 ^ d * 2 ^ (e * 7) := by
  obtain ⟨P, C, d, e, h⟩ := reducer_time
  obtain ⟨t, h1, h2⟩ := h 3 1 branch (ex (ax p)) serial
  exact ⟨P, C, d, e, t, h1, h2⟩

end CSLibExtTest.Logic.CTLStarModelChecking
