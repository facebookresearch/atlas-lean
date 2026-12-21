/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.EarleyStateSets

@[expose] public section

/-!
# Tests for the state sets and completer steps of the Earley recognizer

For the grammar `S → A`, `A → a` and the input `a`, the Earley chart has exactly the four items
`S → ·A`, `A → ·a` (state set `S_0`) and `A → a·`, `S → A·` (state set `S_1`), all with origin
`0`. The only completer step is the pair of `S → ·A` and `A → a·`, in `S_1`, and it adds
`S → A·`. The counting bounds hold there with `I = 4` dotted productions.

For the grammar `S → A`, `A → ε`, with an empty production, and the empty input, the chart has
exactly the three items `S → ·A`, `A → ·` and `S → A·`, all in `S_0`, and the only completer step
pairs `S → ·A` with `A → ·`. With `I = 3` dotted productions, the bound `I * (i + 1)` on the size
of `S_0` is attained.

Codings of letters separate the terminals when they are injective, and may separate them without
being injective.
-/

set_option autoImplicit false

open Cslib.Language

namespace CSLibExtTest.Computability.Languages.ContextFree.EarleyStateSets

/-- The production `S → A`, with `S, A = 0, 1`. -/
abbrev r₀ : ContextFreeRule Bool ℕ := ⟨0, [.nonterminal 1]⟩

/-- The production `A → a`, with `A = 1` and the letter `a = true`. -/
abbrev r₁ : ContextFreeRule Bool ℕ := ⟨1, [.terminal true]⟩

/-- The grammar `S → A`, `A → a`. -/
abbrev gA : ContextFreeGrammar Bool where
  NT := ℕ
  initial := 0
  rules := {r₀, r₁}

/-- `S → ·A` with origin `0`. -/
abbrev i₀ : EarleyItem Bool ℕ := ⟨r₀, 0, [], []⟩

/-- `A → ·a` with origin `0`. -/
abbrev i₁ : EarleyItem Bool ℕ := ⟨r₁, 0, [], []⟩

/-- `A → a·` with origin `0`, after reading `a`. -/
abbrev i₂ : EarleyItem Bool ℕ := ⟨r₁, 1, [], [true]⟩

/-- `S → A·` with origin `0`, after reading `a`. -/
abbrev i₃ : EarleyItem Bool ℕ := ⟨r₀, 1, [], [true]⟩

/-- Every item of the chart of `gA` on `a` is one of the four items. -/
theorem chart_cases {r : ContextFreeRule Bool gA.NT} {k : ℕ} {pre consumed : List Bool}
    (h : EarleyChart gA [true] r k pre consumed) :
    (r = r₀ ∧ k = 0 ∧ pre = [] ∧ consumed = []) ∨ (r = r₁ ∧ k = 0 ∧ pre = [] ∧ consumed = []) ∨
      (r = r₁ ∧ k = 1 ∧ pre = [] ∧ consumed = [true]) ∨
      (r = r₀ ∧ k = 1 ∧ pre = [] ∧ consumed = [true]) := by
  induction h with
  | init hr hinit =>
    simp only [gA, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp_all
  | predict h hnext hr' hinput ih =>
    simp only [gA, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hr' with rfl | rfl <;> simp_all
  | scan h hnext hw ih =>
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> simp_all
  | complete h hnext hr' hinput hcomp ih ihcomp =>
    simp only [gA, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hr' with rfl | rfl <;> simp_all

theorem chart_i₀ : EarleyChart gA [true] r₀ 0 [] [] :=
  EarleyChart.init (by decide) rfl

theorem chart_i₁ : EarleyChart gA [true] r₁ 0 [] [] :=
  EarleyChart.predict chart_i₀ (A := 1) rfl (by decide) rfl

theorem chart_i₂ : EarleyChart gA [true] r₁ 1 [] [true] :=
  EarleyChart.scan chart_i₁ (a := true) rfl (rest := []) rfl

theorem chart_i₃ : EarleyChart gA [true] r₀ 1 [] [true] :=
  EarleyChart.complete chart_i₀ (A := 1) rfl (r' := r₁) (by decide) rfl chart_i₂

/-- The chart of `gA` on `a` consists of exactly the four items. -/
theorem earleyChartItem_iff {s : EarleyItem Bool ℕ} :
    EarleyChartItem gA [true] s ↔ s = i₀ ∨ s = i₁ ∨ s = i₂ ∨ s = i₃ := by
  obtain ⟨r, k, pre, consumed⟩ := s
  constructor
  · intro h
    rcases chart_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · rintro (h | h | h | h) <;> cases h
    · exact chart_i₀
    · exact chart_i₁
    · exact chart_i₂
    · exact chart_i₃

/-- `S_0 = {S → ·A, A → ·a}`. -/
theorem earleyStateSet_zero : earleyStateSet gA [true] 0 = {i₀, i₁} := by
  ext s
  simp only [earleyStateSet, Set.mem_ofPred_eq, earleyChartItem_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h | h | h, hlen⟩ <;> subst h <;> simp_all
  · rintro (h | h) <;> subst h <;> simp

/-- `S_1 = {A → a·, S → A·}`. -/
theorem earleyStateSet_one : earleyStateSet gA [true] 1 = {i₂, i₃} := by
  ext s
  simp only [earleyStateSet, Set.mem_ofPred_eq, earleyChartItem_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h | h | h, hlen⟩ <;> subst h <;> simp_all
  · rintro (h | h) <;> subst h <;> simp

/-- `S_0` has no completed item, hence no completer step. -/
theorem earleyCompleterSteps_zero : earleyCompleterSteps gA [true] 0 = ∅ := by
  ext ⟨s, s'⟩
  simp only [earleyCompleterSteps, Set.mem_ofPred_eq, earleyStateSet_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro - (h | h) <;> subst h <;> simp

/-- The only completer step of `S_1` pairs `S → ·A` with `A → a·`. -/
theorem earleyCompleterSteps_one : earleyCompleterSteps gA [true] 1 = {(i₀, i₂)} := by
  ext ⟨s, s'⟩
  simp only [earleyCompleterSteps, Set.mem_ofPred_eq, earleyStateSet_one, earleyChartItem_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h | h | h | h, h' | h', -, hpre, hnext⟩ <;> subst h h' <;> simp_all
  · rintro ⟨rfl, rfl⟩
    simp

/-- The completer step of `S_1` adds `S → A·`, an item of `S_1`. -/
example : i₀.completeWith i₂ = i₃ ∧ i₀.completeWith i₂ ∈ earleyStateSet gA [true] 1 :=
  ⟨rfl, completeWith_mem_earleyStateSet (by rw [earleyCompleterSteps_one]; rfl)⟩

/-- `gA` has `I = 2 + 2 = 4` dotted productions. -/
theorem sum_gA : ∑ r ∈ gA.rules, (r.output.length + 1) = 4 := by
  rw [Finset.sum_pair (by decide : r₀ ≠ r₁)]
  rfl

/-- The general counting bounds, at `i = 1` for `gA` on `a`: `S_1`, which has two items and one
completer step, has at most `4 * 2` items, its item `A → a·` is the completed item of at most
`4 * 2` completer steps, and it has at most `4 * 2 * 2 ^ 2` completer steps. -/
example : (earleyStateSet gA [true] 1).encard ≤ (4 * 2 : ℕ) ∧
    {s | (s, i₂) ∈ earleyCompleterSteps gA [true] 1}.encard ≤ (4 * 2 : ℕ) ∧
    (earleyCompleterSteps gA [true] 1).encard ≤ (4 * 2 * 2 ^ 2 : ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [sum_gA] using encard_earleyStateSet_le (g := gA) [true] 1
  · simpa [sum_gA] using encard_setOf_mem_earleyCompleterSteps_le (g := gA) (w := [true]) (i := 1)
      i₂
  · simpa [sum_gA] using encard_earleyCompleterSteps_le (g := gA) [true] 1

/-- The empty production `A → ε`, with `A = 1`. -/
abbrev r₂ : ContextFreeRule Bool ℕ := ⟨1, []⟩

/-- The grammar `S → A`, `A → ε`. -/
abbrev gE : ContextFreeGrammar Bool where
  NT := ℕ
  initial := 0
  rules := {r₀, r₂}

/-- `A → ·` with origin `0`: a completed item, since `A → ε` has an empty right-hand side. -/
abbrev j₁ : EarleyItem Bool ℕ := ⟨r₂, 0, [], []⟩

/-- `S → A·` with origin `0`, on the empty input. -/
abbrev j₂ : EarleyItem Bool ℕ := ⟨r₀, 1, [], []⟩

/-- Every item of the chart of `gE` on the empty input is one of the three items. -/
theorem chartE_cases {r : ContextFreeRule Bool gE.NT} {k : ℕ} {pre consumed : List Bool}
    (h : EarleyChart gE [] r k pre consumed) :
    (r = r₀ ∧ k = 0 ∧ pre = [] ∧ consumed = []) ∨ (r = r₂ ∧ k = 0 ∧ pre = [] ∧ consumed = []) ∨
      (r = r₀ ∧ k = 1 ∧ pre = [] ∧ consumed = []) := by
  induction h with
  | init hr hinit =>
    simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp_all
  | predict h hnext hr' hinput ih =>
    simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hr' with rfl | rfl <;> simp_all
  | scan h hnext hw ih => simp at hw
  | complete h hnext hr' hinput hcomp ih ihcomp =>
    simp only [gE, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases ih with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hr' with rfl | rfl <;> simp_all

theorem chartE_i₀ : EarleyChart gE [] r₀ 0 [] [] :=
  EarleyChart.init (by decide) rfl

theorem chartE_j₁ : EarleyChart gE [] r₂ 0 [] [] :=
  EarleyChart.predict chartE_i₀ (A := 1) rfl (by decide) rfl

theorem chartE_j₂ : EarleyChart gE [] r₀ 1 [] [] :=
  EarleyChart.complete chartE_i₀ (A := 1) rfl (r' := r₂) (by decide) rfl chartE_j₁

/-- The chart of `gE` on the empty input consists of exactly the three items. -/
theorem earleyChartItemE_iff {s : EarleyItem Bool ℕ} :
    EarleyChartItem gE [] s ↔ s = i₀ ∨ s = j₁ ∨ s = j₂ := by
  obtain ⟨r, k, pre, consumed⟩ := s
  constructor
  · intro h
    rcases chartE_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · rintro (h | h | h) <;> cases h
    · exact chartE_i₀
    · exact chartE_j₁
    · exact chartE_j₂

/-- With the empty production, `S_0 = {S → ·A, A → ·, S → A·}`. -/
theorem earleyStateSetE_zero : earleyStateSet gE [] 0 = {i₀, j₁, j₂} := by
  ext s
  simp only [earleyStateSet, Set.mem_ofPred_eq, earleyChartItemE_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h | h, -⟩ <;> subst h <;> simp
  · rintro (h | h | h) <;> subst h <;> simp

/-- The only completer step of `S_0` pairs `S → ·A` with the completed item `A → ·`. -/
theorem earleyCompleterStepsE_zero : earleyCompleterSteps gE [] 0 = {(i₀, j₁)} := by
  ext ⟨s, s'⟩
  simp only [earleyCompleterSteps, Set.mem_ofPred_eq, earleyStateSetE_zero, earleyChartItemE_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h | h | h, h' | h' | h', -, hpre, hnext⟩ <;> subst h h' <;> simp_all
  · rintro ⟨rfl, rfl⟩
    simp

/-- `gE` has `I = 2 + 1 = 3` dotted productions. -/
theorem sum_gE : ∑ r ∈ gE.rules, (r.output.length + 1) = 3 := by
  rw [Finset.sum_pair (by decide : r₀ ≠ r₂)]
  rfl

/-- The bound `I * (i + 1)` of `encard_earleyStateSet_le` is attained, with an empty production:
for `gE` on the empty input, `S_0` has exactly `3 * (0 + 1)` items. -/
example : (earleyStateSet gE [] 0).encard = 3 ∧
    (earleyStateSet gE [] 0).encard ≤ ((∑ r ∈ gE.rules, (r.output.length + 1)) * (0 + 1) : ℕ) := by
  refine ⟨?_, encard_earleyStateSet_le [] 0⟩
  rw [earleyStateSetE_zero, Set.encard_insert_of_notMem (by simp), Set.encard_pair (by simp)]
  rfl

/-- Injective codings separate the terminals. -/
example : SeparatesTerminals gA Bool.toNat :=
  separatesTerminals_of_injective fun a b h ↦ by cases a <;> cases b <;> simp_all

/-- `S → 0` over the letters `ℕ`: the coding sending `0` to `0` and every other letter to `1`
separates its terminal although it is not injective. -/
example : SeparatesTerminals
    ({ NT := Unit, initial := (), rules := {⟨(), [.terminal 0]⟩} } : ContextFreeGrammar ℕ)
    (fun n ↦ if n = 0 then 0 else 1) := by
  intro r hr a b ha hb
  simp only [Finset.mem_singleton] at hr
  subst hr
  simp only [List.mem_singleton, Symbol.terminal.injEq] at ha
  subst ha
  by_contra hne
  simp [hne] at hb

/-- A constant coding does not separate the terminal `a` from the other letter. -/
example : ¬ SeparatesTerminals gA (fun _ ↦ 0) := fun h ↦
  absurd (h r₁ (by decide) true false (by simp) rfl) (by decide)

end CSLibExtTest.Computability.Languages.ContextFree.EarleyStateSets
