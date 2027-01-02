/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.ReactiveDesign

/-!
# Tests for reactive design specifications
-/

open Cslib.LTL

-- With no variables and no temporal tests, only the initial implication matters.
example (w : Cslib.ωSequence (Set Empty)) (p q : PropFormula Empty) :
    Word.Satisfies (fun s a => a ∈ s) w (reactiveDesignSpecification ∅ p [] [] q [] []) ↔
      (p.eval (w 0) → q.eval (w 0)) := by
  change Word.Satisfies _ w
    (.imp (.and p.toLTL (.and .top .top)) (.and q.toLTL (.and .top .top))) ↔ _
  simp only [Word.Satisfies.imp_iff, Word.Satisfies.and_iff, Word.Satisfies.top_iff,
    satisfies_toLTL, and_true]

-- Here `false` names the input and `true` names the output. The environment reads the
-- current output and the next input. The system tests both variables under next.
example :
    reactiveDesignSpecification ({false} : Set Bool)
      (.atom true) [.and (.atom (.inl true)) (.not (.atom (.inr ⟨false, rfl⟩)))] [.atom true]
      .top [.atom (.inr true), .atom (.inr false)] [.atom false, .not (.atom true)] =
    Formula.imp
      (.and (.atom true)
        (.and (.and (.always (.and (.atom true) (.not (.next (.atom false))))) .top)
          (.and (.always (.eventually (.atom true))) .top)))
      (.and .top
        (.and (.and (.always (.next (.atom true))) (.and (.always (.next (.atom false))) .top))
          (.and (.always (.eventually (.atom false)))
            (.and (.always (.eventually (.not (.atom true)))) .top)))) := by
  rfl

-- The environment tests the initial output and the system tests the initial input.
-- From this initial state the only successor turns the input on and the output off.
example :
    let G := reactiveDesignGame ({false} : Set Bool)
      (.atom true) [.atom (.inl true), .atom (.inr ⟨false, rfl⟩)] []
      (.not (.atom false)) [.atom (.inr false), .not (.atom (.inr true))] []
    (∅, Set.univ) ∈ G.θs ∧ (∅, ∅) ∉ G.θs ∧ (Set.univ, Set.univ) ∉ G.θs ∧
      G.ρe (∅, Set.univ) Set.univ ∧ ¬ G.ρe (∅, Set.univ) ∅ ∧ ¬ G.ρe (Set.univ, ∅) Set.univ ∧
      G.ρs (∅, Set.univ) Set.univ ∅ ∧ ¬ G.ρs (∅, Set.univ) ∅ ∅ ∧
      ¬ G.ρs (∅, Set.univ) Set.univ Set.univ := by
  simp [reactiveDesignGame, PropFormula.eval]

-- Even a deadlock caused by the environment is a loss for the system.
example :
    let G := reactiveDesignGame (∅ : Set Empty) .top [.not .top] [] .top [] []
    G.IsPlay (some 0) (fun _ => (∅, ∅)) ∧ ¬ G.IsWinningPlay (some 0) (fun _ => (∅, ∅)) := by
  simp [ReactiveDesignGame.IsWinningPlay, ReactiveDesignGame.IsPlay, reactiveDesignGame,
    PropFormula.eval]

-- An input without a legal response does not make a prefix maximal if another input works.
-- Here the system requires the next input to be true, then forbids every further move.
example :
    let G := reactiveDesignGame (Set.univ : Set Unit) .top [] []
      .top [.not (.atom (.inl ())), .atom (.inr ())] []
    ¬ G.IsPlay (some 0) (fun _ => (∅, ∅)) ∧
      G.IsPlay (some 1) (fun i => (if i = 0 then ∅ else Set.univ, ∅)) ∧
      ¬ G.IsPlay (some 1) (fun _ => (∅, ∅)) := by
  simp [ReactiveDesignGame.IsPlay, reactiveDesignGame, PropFormula.eval]
  exact ⟨Set.univ, (), Set.mem_univ _⟩

-- With no constraints the infinite sequence wins and no finite prefix is maximal.
example (k : ℕ) :
    let G := reactiveDesignGame (∅ : Set Empty) .top [] [] .top [] []
    G.IsWinningPlay none (fun _ => (∅, ∅)) ∧ ¬ G.IsPlay (some k) (fun _ => (∅, ∅)) := by
  simp [ReactiveDesignGame.IsWinningPlay, ReactiveDesignGame.IsPlay, reactiveDesignGame,
    PropFormula.eval, Cslib.Games.GR1Holds]

-- With only recurrence tests, compare the winning condition with the original LTL implication.
example {V : Type} [finV : Finite V] (I : Set V) (p q : List (PropFormula V))
    (π : ℕ → Set ↥I × Set ↥(Iᶜ : Set V)) :
    (reactiveDesignGame I .top [] p .top [] q).IsWinningPlay none π ↔
      Word.Satisfies (fun s a => a ∈ s)
        ⟨fun i => Subtype.val '' (π i).1 ∪ Subtype.val '' (π i).2⟩
        (reactiveDesignSpecification I .top [] p .top [] q) := by
  let w : Cslib.ωSequence (Set V) := ⟨fun i => Subtype.val '' (π i).1 ∪ Subtype.val '' (π i).2⟩
  let justice (js : List (PropFormula V)) :=
    js.foldr (fun j rest => Formula.and j.toLTL.eventually.always rest) .top
  have h (js : List (PropFormula V)) :
      Word.Satisfies (fun s a => a ∈ s) w (justice js) ↔
        ∀ i : Fin js.length, ∃ᶠ k in Filter.atTop, (js.get i).eval (w k) := by
    induction js with
    | nil => simp [justice, Word.Satisfies.top_iff]
    | cons j js ih =>
      change Word.Satisfies _ w (.and j.toLTL.eventually.always (justice js)) ↔ _
      rw [Word.Satisfies.and_iff, ih, Word.Satisfies.always_eventually_iff]
      simp [satisfiesAt_toLTL, Fin.forall_fin_succ]
  change _ ↔ Word.Satisfies _ w
    (.imp (.and .top (.and .top (justice p))) (.and .top (.and .top (justice q))))
  simp only [Word.Satisfies.imp_iff, Word.Satisfies.and_iff, Word.Satisfies.top_iff, true_and, h]
  simp [ReactiveDesignGame.IsWinningPlay, ReactiveDesignGame.IsPlay, reactiveDesignGame,
    PropFormula.eval, Cslib.Games.GR1Holds, w]
