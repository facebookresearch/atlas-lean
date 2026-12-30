/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.CatalyticChoices

/-!
# Tests for valid catalytic machines with choices

Client examples that use only the unfolding lemmas: a valid machine has finitely many states, a
catalytic space of at most `2 ^ s n` and restores its catalytic content on every sequence of
choices; every kind of computation with choices requires a valid machine; and a machine that
computes a function with bounded error also computes it with unbounded error. The machine that
halts at once is valid with work space `0` and catalytic space `0`, and not valid with work space
`0` and catalytic space `2`.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Catalytic.CatalyticChoicesTests

open Cslib.Complexity.Catalytic _root_.Turing

variable {State : Type*} (tm : MultiTapeTM 3 Bool State) (s c : ℕ → ℕ) (f : List Bool → Bool)

-- A valid machine has finitely many states and a catalytic space of at most `2 ^ s n`.
example (h : ValidWithChoices tm s c) : Finite State :=
  ((validWithChoices_iff tm s c).1 h).1
example (h : ValidWithChoices tm s c) (n : ℕ) : c n ≤ 2 ^ s n :=
  ((validWithChoices_iff tm s c).1 h).2.1 n

-- A valid machine halts with its catalytic content restored on every sequence of choices, and
-- its work tape keeps length `s n`.
example (h : ValidWithChoices tm s c) (x : List Bool) (τ : Fin (c x.length) → Bool)
    (ω : ℕ → Bool) : ∃ T : ℕ,
      (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ) (List.ofFn fun i : Fin (T + 1) ↦ ω i)
        (s x.length)) T).workTapes 0 = tapeOfList (List.ofFn τ) ∧
      ∀ j : ℕ, WorkTapeConfined (s x.length) (tm.runFrom (choicesStart tm.q₀ x (List.ofFn τ)
        (List.ofFn fun i : Fin (T + 1) ↦ ω i) (s x.length)) j) := by
  obtain ⟨T, hT⟩ := ((validWithChoices_iff tm s c).1 h).2.2 x τ ω
  exact ⟨T, hT.restores, hT.work_tape⟩

-- Every kind of computation with choices requires a valid machine.
example (h : NondeterministicallyComputes tm s c f) : ValidWithChoices tm s c :=
  ((nondeterministicallyComputes_iff tm s c f).1 h).1
example (h : CoNondeterministicallyComputes tm s c f) : ValidWithChoices tm s c :=
  ((coNondeterministicallyComputes_iff tm s c f).1 h).1
example (h : BoundedErrorComputes tm s c f) : ValidWithChoices tm s c :=
  ((boundedErrorComputes_iff tm s c f).1 h).1
example (h : UnboundedErrorComputes tm s c f) : ValidWithChoices tm s c :=
  ((unboundedErrorComputes_iff tm s c f).1 h).1
example (h : ZeroErrorComputes tm s c f) : ValidWithChoices tm s c :=
  ((zeroErrorComputes_iff tm s c f).1 h).1

-- Bounded error implies unbounded error: at least two thirds of the choice strings is more than
-- half of them.
example (h : BoundedErrorComputes tm s c f) : UnboundedErrorComputes tm s c f := by
  rw [boundedErrorComputes_iff] at h
  rw [unboundedErrorComputes_iff]
  refine ⟨h.1, fun x τ ↦ ?_⟩
  obtain ⟨T, hhalt, hcount⟩ := h.2 x τ
  refine ⟨T, hhalt, ?_⟩
  have hpos : 0 < 2 ^ (T + 1) := Nat.two_pow_pos (T + 1)
  omega

/-! ### The machine that halts at once -/

-- With one state, it halts at its first step without moving or writing.
private def haltNow : MultiTapeTM 3 Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ ↦ ⟨0, fun _ ↦ (none, 0), none, none⟩

-- A step of `haltNow` halts and keeps every tape and head.
private theorem step_haltNow {x : List Bool} (cfg : Cfg 3 Bool Unit x) :
    (haltNow.step cfg).workTapes = cfg.workTapes ∧
      (haltNow.step cfg).workTapePos = cfg.workTapePos ∧ (haltNow.step cfg).state = none := by
  rcases h : cfg.state with _ | q
  · rw [MultiTapeTM.step_of_halt h]
    exact ⟨rfl, rfl, h⟩
  · rw [MultiTapeTM.step_of_state h, haltNow, MultiTapeTM.tr_ofTr]
    refine ⟨?_, ?_, rfl⟩
    · funext i
      simp [Action.apply]
    · funext i
      simp [Action.apply]

-- Every run of `haltNow` keeps every tape and head.
private theorem runFrom_haltNow {x : List Bool} (cfg : Cfg 3 Bool Unit x) (j : ℕ) :
    (haltNow.runFrom cfg j).workTapes = cfg.workTapes ∧
      (haltNow.runFrom cfg j).workTapePos = cfg.workTapePos := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have h := step_haltNow (haltNow.runFrom cfg j)
    rw [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    exact ⟨h.1.trans ih.1, h.2.1.trans ih.2⟩

-- `haltNow` is valid with work space `0` and catalytic space `0`.
example : ValidWithChoices haltNow (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [validWithChoices_iff]
  refine ⟨inferInstance, fun _ ↦ Nat.zero_le _, fun x τ ω ↦ ⟨1, ?_⟩⟩
  have hτ : List.ofFn τ = [] := List.ofFn_eq_nil_iff.2 rfl
  have hstart := choicesStart_eq haltNow.q₀ x (List.ofFn τ)
    (List.ofFn fun i : Fin (1 + 1) ↦ ω i) 0
  have htapes := fun j ↦ (runFrom_haltNow (choicesStart haltNow.q₀ x (List.ofFn τ)
    (List.ofFn fun i : Fin (1 + 1) ↦ ω i) 0) j).1
  have hpos := fun j ↦ (runFrom_haltNow (choicesStart haltNow.q₀ x (List.ofFn τ)
    (List.ofFn fun i : Fin (1 + 1) ↦ ω i) 0) j).2
  rw [hstart] at htapes hpos
  refine ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  all_goals rw [hstart]
  · exact (step_haltNow _).2.2
  · rw [htapes 1]
    rfl
  · rw [workTapeConfined_iff, htapes j, hpos j]
    exact ⟨⟨[], rfl, rfl⟩, by simp, by simp⟩
  · refine ⟨⟨[], rfl, ?_⟩, ?_, ?_⟩
    · rw [htapes j, hτ]
      rfl
    · rw [hpos j]
      simp
    · rw [hpos j]
      simp
  · rw [htapes j]
    rfl
  · rw [hpos j, hpos (j + 1)]

-- `haltNow` is not valid with work space `0` and catalytic space `2`: the catalytic space exceeds
-- `2 ^ 0`.
example : ¬ ValidWithChoices haltNow (fun _ ↦ 0) (fun _ ↦ 2) := fun h ↦
  absurd (((validWithChoices_iff haltNow _ _).1 h).2.1 0) (by decide)

end Cslib.Complexity.Catalytic.CatalyticChoicesTests
