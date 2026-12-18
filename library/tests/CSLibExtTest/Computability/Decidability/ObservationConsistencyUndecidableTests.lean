/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ObservationConsistencyUndecidable

@[expose] public section

/-!
# Tests for observation consistency and one-turn pushdown automata
-/

set_option autoImplicit false

open Cslib.Automata Cslib.Decidability Cslib.SupervisoryControl.ObservationConsistency

namespace CSLibExtTest.Computability.Decidability.ObservationConsistencyUndecidable

/-! ### Projections, prefix-closed languages and observation consistency -/

/-- The projection onto `{0, 2}` keeps the letters `0` and `2`, in order. -/
example : proj ({0, 2} : Finset ℕ) [0, 1, 2, 3, 0] = [0, 2, 0] := by decide

/-- The language of the prefixes of `1 2`. -/
def prefixesOneTwo : Language ℕ := {w | w ∈ [[], [1], [1, 2]]}

/-- The prefixes of `1 2` form a prefix-closed language. -/
example : IsPrefixClosed prefixesOneTwo := by
  intro w hw u hu
  change w ∈ [[], [1], [1, 2]] at hw
  change u ∈ [[], [1], [1, 2]]
  rw [← List.mem_inits] at hu
  revert u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> decide

/-- A language that holds `1 2` but not its prefix `1` is not prefix-closed. -/
example : ¬IsPrefixClosed ({w | w = [1, 2]} : Language ℕ) := fun h => by
  have := h [1, 2] rfl [1] ⟨[2], rfl⟩
  change [1] = [1, 2] at this
  simp at this

/-- The language of the prefixes of `2 4` and of `3 5`. -/
def twoBranches : Language ℕ := {w | w ∈ [[], [2], [2, 4], [3], [3, 5]]}

/-- With high-level events `4, 5` and observable events `2, 3`, the prefixes of `2 4` and `3 5`
are not observation consistent: the high-level strings `4` and `5` have the same (empty)
high-level observation, but their only preimages `2 4` and `3 5` are observed as `2` and `3`. -/
example : ¬ObservationConsistent ({4, 5} : Finset ℕ) {2, 3} twoBranches := by
  intro h
  obtain ⟨s, hs, s', hs', h₁, h₂, h₃⟩ := h [4] [5]
    ⟨[2, 4], (by decide : [2, 4] ∈ [[], [2], [2, 4], [3], [3, 5]]), by decide⟩
    ⟨[3, 5], (by decide : [3, 5] ∈ [[], [2], [2, 4], [3], [3, 5]]), by decide⟩ (by decide)
  change s ∈ [[], [2], [2, 4], [3], [3, 5]] at hs
  change s' ∈ [[], [2], [2, 4], [3], [3, 5]] at hs'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs hs'
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases hs' with rfl | rfl | rfl | rfl | rfl <;>
    revert h₁ h₂ h₃ <;> decide

/-- The language of the prefixes of `2 4`. -/
def oneBranch : Language ℕ := {w | w ∈ [[], [2], [2, 4]]}

/-- With the second branch removed, the prefixes of `2 4` are observation consistent for the
same events: `2` and `2 4` have the high-level projections `[]` and `4`, and both are observed
as `2`. -/
example : ObservationConsistent ({4, 5} : Finset ℕ) {2, 3} oneBranch := by
  rintro t t' ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ -
  have h₁ : [2] ∈ oneBranch := (by decide : [2] ∈ [[], [2], [2, 4]])
  have h₂ : [2, 4] ∈ oneBranch := (by decide : [2, 4] ∈ [[], [2], [2, 4]])
  change u ∈ [[], [2], [2, 4]] at hu
  change u' ∈ [[], [2], [2, 4]] at hu'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hu'
  rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
  all_goals first
    | exact ⟨_, h₁, _, h₁, by decide, by decide, by decide⟩
    | exact ⟨_, h₁, _, h₂, by decide, by decide, by decide⟩
    | exact ⟨_, h₂, _, h₁, by decide, by decide, by decide⟩
    | exact ⟨_, h₂, _, h₂, by decide, by decide, by decide⟩

/-! ### Encoded instances -/

/-- A one-turn deterministic pushdown automaton for the prefixes of the words `0ⁿ 1ᵐ` with
`m ≤ n`. The bottom symbol is `0`. In state `0` it pushes a `1` on each input `0`; on an input `1`
it pops a `1` and moves to state `1`, where it pops a `1` on each input `1`. -/
def countUp : EncodedInstance where
  trans := [(((0, some 0), 0), (0, [1, 0])), (((0, some 0), 1), (0, [1, 1])),
    (((0, some 1), 1), (1, [])), (((1, some 1), 1), (1, []))]
  start := 0
  startStack := 0
  accept := [0, 1]
  alphabet := [0, 1]
  high := [1]
  observable := [0]

/-- `0 0 1` is accepted: reading it leads to the accepting state `1`. -/
example : [0, 0, 1] ∈ countUp.language :=
  ⟨⟨1, [], [1, 0]⟩,
    .head (.consume (q' := 0) (pushed := [1, 0]) (by decide))
      (.head (.consume (q' := 0) (pushed := [1, 1]) (by decide))
        (.single (.consume (q' := 1) (pushed := []) (by decide)))),
    rfl, (by decide : 1 ∈ [0, 1])⟩

/-- `1` is not accepted: the automaton has no move from its initial configuration on `1`. -/
example : [1] ∉ countUp.language := by
  rintro ⟨c, hc, hin, -⟩
  rcases Relation.ReflTransGen.cases_head hc with rfl | ⟨c', hstep, -⟩
  · simp [PDA.initConfig] at hin
  · change PDA.Step countUp.toPDA ⟨0, [1], [0]⟩ c' at hstep
    cases hstep with
    | epsilon h => simp [EncodedInstance.toPDA, countUp] at h
    | consume h => simp [EncodedInstance.toPDA, countUp] at h

/-- `countUp` is one-turn: a step that shrinks the stack leads to state `1`, from which every
step stays in state `1` and pops. -/
example : IsOneTurn countUp.toPDA := by
  have key : ∀ {c c' : PDA.Config ℕ ℕ ℕ}, PDA.Step countUp.toPDA c c' →
      (c'.stack.length < c.stack.length → c'.state = 1) ∧
        (c.state = 1 → c'.state = 1 ∧ c'.stack.length ≤ c.stack.length) := by
    intro c c' h
    cases h with
    | epsilon h => simp [EncodedInstance.toPDA, countUp] at h
    | consume h =>
      simp only [EncodedInstance.toPDA, countUp, List.mem_toFinset, List.mem_map,
        List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
      obtain ⟨e, ⟨he, hkey⟩, hy⟩ := h
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [Prod.mk.injEq, Option.some.injEq] at hkey hy <;>
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkey <;> obtain ⟨rfl, rfl⟩ := hy <;> simp
  intro w c₁ c₂ c₃ c₄ _ h₁₂ h₂₃ h₃₄ hlt
  have hc₃ : c₃.state = 1 := by
    clear h₃₄
    induction h₂₃ with
    | refl => exact (key h₁₂).1 hlt
    | tail _ hstep ih => exact ((key hstep).2 ih).1
  exact ((key h₃₄).2 hc₃).2

/-- A single-state automaton that pushes a `1` on input `0` when only the bottom symbol `0` is on
its stack, and pops a `1` on input `1`. -/
def pushPop : EncodedInstance where
  trans := [(((0, some 0), 0), (0, [1, 0])), (((0, some 1), 1), (0, []))]
  start := 0
  startStack := 0
  accept := [0]
  alphabet := [0, 1]
  high := []
  observable := []

/-- `pushPop` is not one-turn: on the input `0 1 0` its stack grows, shrinks and grows again. -/
example : ¬IsOneTurn pushPop.toPDA := by
  intro h
  have := h [0, 1, 0] ⟨0, [1, 0], [1, 0]⟩ ⟨0, [0], [0]⟩ ⟨0, [0], [0]⟩ ⟨0, [], [1, 0]⟩
    (.single (.consume (q' := 0) (pushed := [1, 0]) (by decide)))
    (.consume (q' := 0) (pushed := []) (by decide)) .refl
    (.consume (q' := 0) (pushed := [1, 0]) (by decide)) (by decide)
  simp at this

/-- An instance whose high-level events are not letters of its alphabet is not valid. -/
example : ¬({ countUp with high := [7] } : EncodedInstance).IsValid := fun h => by
  have := h.2.2.2.2.2.1 7 List.mem_cons_self
  simp [countUp] at this

/-- A single-state automaton that reads `0` and leaves its stack, the bottom symbol `0`, as it is:
it accepts the words `0ⁿ`. -/
def zeros : EncodedInstance where
  trans := [(((0, some 0), 0), (0, [0]))]
  start := 0
  startStack := 0
  accept := [0]
  alphabet := [0]
  high := [0]
  observable := []

/-- Every configuration that `zeros` reaches is in state `0` with stack `0`, after reading only
the letter `0`. -/
theorem zeros_reach {w : List ℕ} {c : PDA.Config ℕ ℕ ℕ}
    (h : zeros.toPDA.Derives (zeros.toPDA.initConfig w) c) :
    ∃ v, w = v ++ c.input ∧ (∀ a ∈ v, a = 0) ∧ c.state = 0 ∧ c.stack = [0] := by
  induction h with
  | refl => exact ⟨[], rfl, by simp, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨v, hw, hv, hq, hs⟩ := ih
    cases hstep with
    | epsilon hm => simp [EncodedInstance.toPDA, zeros] at hm
    | consume hm =>
      simp only at hq hs hw
      subst hq
      obtain ⟨rfl, rfl⟩ := List.cons.inj hs
      simp only [EncodedInstance.toPDA, zeros, List.mem_toFinset, List.mem_map, List.mem_filter,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hm
      obtain ⟨e, ⟨rfl, hkey⟩, hy⟩ := hm
      simp only [Prod.mk.injEq, Option.some.injEq] at hkey hy
      obtain ⟨⟨-, rfl⟩, -⟩ := hkey
      obtain ⟨rfl, rfl⟩ := hy
      refine ⟨v ++ [0], by simpa using hw, fun b hb => ?_, rfl, rfl⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact hv b hb
      · exact List.mem_singleton.mp hb

/-- `zeros` accepts exactly the words all of whose letters are `0`. -/
theorem mem_zeros_language {w : List ℕ} : w ∈ zeros.language ↔ ∀ a ∈ w, a = 0 := by
  constructor
  · rintro ⟨c, hc, hin, -⟩
    obtain ⟨v, rfl, hv, -, -⟩ := zeros_reach hc
    simpa [hin] using hv
  · intro hw
    refine ⟨⟨0, [], [0]⟩, ?_, rfl, (by decide : 0 ∈ [0])⟩
    change zeros.toPDA.Derives ⟨0, w, [0]⟩ ⟨0, [], [0]⟩
    induction w with
    | nil => exact .refl
    | cons a w ih =>
      obtain rfl := hw a List.mem_cons_self
      exact .head (.consume (q' := 0) (pushed := [0]) (s := []) (by decide))
        (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

/-- `zeros` is a valid instance: it is finitely supported and deterministic, it is one-turn since
its stack never changes, and its language is prefix-closed and uses only the letter `0` of its
alphabet. -/
example : zeros.IsValid := by
  have hnone : ∀ q γ, zeros.toPDA.step q none γ = ∅ := fun q γ => by
    simp [EncodedInstance.toPDA, zeros]
  refine ⟨⟨{0}, {0}, {0}, by simp [EncodedInstance.toPDA, zeros],
      by simp [EncodedInstance.toPDA, zeros], ?_, ?_⟩,
    ⟨fun q γ => by simp [hnone], fun q a γ => ?_, fun q γ h => by simp [hnone] at h⟩,
    ?_, ?_, ?_, by simp [zeros], by simp [zeros]⟩
  · intro q _ opt γ _ y hy
    simp only [EncodedInstance.toPDA, zeros, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hy
    obtain ⟨e, ⟨rfl, -⟩, rfl⟩ := hy
    simp
  · intro q _ a ha γ _
    have ha' : a ≠ 0 := by simpa using ha
    simp [EncodedInstance.toPDA, zeros, Ne.symm ha']
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [zeros])
  · intro w c₁ c₂ c₃ c₄ h₁ h₁₂ _ _ hlt
    obtain ⟨-, -, -, -, hs₁⟩ := zeros_reach h₁
    obtain ⟨-, -, -, -, hs₂⟩ := zeros_reach (h₁.tail h₁₂)
    rw [hs₁, hs₂] at hlt
    exact absurd hlt (lt_irrefl _)
  · intro w hw u hu
    rw [mem_zeros_language] at hw ⊢
    exact fun a ha => hw a (hu.subset ha)
  · intro w hw a ha
    rw [mem_zeros_language.mp hw a ha]
    exact List.mem_cons_self

/-! ### The main theorem -/

example : ¬∃ p : EncodedInstance → Prop, TM2Decidable p ∧
    ∀ I : EncodedInstance, I.IsValid →
      (p I ↔ ObservationConsistent I.high.toFinset I.observable.toFinset I.language) :=
  not_tm2Decidable_observationConsistent

end CSLibExtTest.Computability.Decidability.ObservationConsistencyUndecidable
