/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ExistentialRulePathQueries
import Mathlib.Computability.RegularExpressions

/-!
# Tests for regular path query entailment under existential rules

Relation names and constants are natural numbers; `c n` is the constant `n`.
* The instance `I₁` with the binary facts `0(c 1, c 2)` and `1(c 2, c 3)` satisfies the regular
  path query of the language `{0 1}`, through the path `c 1 → c 2 → c 3`.
* The query of the language `{ε}` holds in `I₁`, which has a term, and fails in the instance whose
  only fact is the nullary fact of relation `0`, which has no term.
* The ternary fact `0(c 1, c 2, c 3)` is a higher-arity edge but not a binary one, so the
  language `{0}` holds in its higher-arity reading only.
* The rule `0(x) → ∃ z, 1(x, z)` and the database `{0(c 0)}` entail the query of the language
  `{1}`: every model has an edge labelled `1` out of `c 0`.
* The ruleset of that rule is a ruleset, and the rule is a rule of `RestrictedChase` with one head
  atom; the rule `0(x, y), 1(y) → 2(y)` is sticky with the position `0` of relation `2` marked; and
  the empty set of rules is a finite unification set, with every union of conjunctive queries its
  own rewriting.
* The rules `B(y, y) → C(y, y)` and `C(w, z) → D(z)` are not sticky: the join variable `y` makes
  both positions of `C` marked, and then `w`, at a marked position, would have to occur in `D(z)`.
  Neither are `E(u, u) → A(u)`, `A(x) → C(x, x)` and `C(w, z) → D(z)`, where the marked position
  of `A` carries `x` to both positions of `C`.
-/

namespace CSLibExtTest.Databases.ExistentialRulePathQueries

open Cslib.Databases.ExistentialRulePathQueries
open Cslib.Databases.TgdEgdChase (TGD ChaseDB atomVars)
open Cslib.Databases.ConjunctiveQueries.WithConstants (Term Query)

/-! ### A binary path -/

private def I₁ : ℕ → Set (List Term) := fun r =>
  if r = 0 then {[.const 1, .const 2]} else if r = 1 then {[.const 2, .const 3]} else ∅

/-- The query of the language `{0 1}`. -/
private def q01 : RPQ :=
  ⟨(RegularExpression.char 0 * RegularExpression.char 1 : RegularExpression ℕ).matches', _, rfl⟩

example : q01.Holds I₁ := by
  rw [RPQ.holds_iff]
  refine ⟨.const 1, .const 3,
    (isTermOf_iff _ _).2 ⟨0, [.const 1, .const 2], by simp [I₁], by simp⟩,
    (isTermOf_iff _ _).2 ⟨1, [.const 2, .const 3], by simp [I₁], by simp⟩, ?_⟩
  rw [pathAtom_iff]
  refine ⟨[0, 1], ?_, .cons (u := .const 2) (by simp [I₁]) (.cons (by simp [I₁]) (.nil _))⟩
  change [0, 1] ∈
    (RegularExpression.char 0 * RegularExpression.char 1 : RegularExpression ℕ).matches'
  rw [RegularExpression.matches'_mul, RegularExpression.matches'_char,
    RegularExpression.matches'_char]
  exact Language.mem_mul.2 ⟨[0], rfl, [1], rfl, rfl⟩

/-! ### The empty word -/

/-- The query of the language `{ε}`. -/
private def qε : RPQ := ⟨(1 : RegularExpression ℕ).matches', _, rfl⟩

private theorem nil_mem_qε : [] ∈ qε.lang := by
  change [] ∈ (1 : RegularExpression ℕ).matches'
  rw [RegularExpression.matches'_epsilon]
  exact Language.nil_mem_one

example : qε.Holds I₁ :=
  qε.holds_of_nil_mem nil_mem_qε
    ⟨.const 1, (isTermOf_iff _ _).2 ⟨0, [.const 1, .const 2], by simp [I₁], by simp⟩⟩

/-- An instance whose only fact is nullary. -/
private def I₀ : ℕ → Set (List Term) := fun r => if r = 0 then {[]} else ∅

example : ¬qε.Holds I₀ := by
  rw [RPQ.holds_iff]
  rintro ⟨s, t, hs, -, -⟩
  obtain ⟨r, row, hrow, hs⟩ := (isTermOf_iff _ _).1 hs
  by_cases hr : r = 0
  · subst hr
    have hrow' : row = [] := by simpa [I₀] using hrow
    simp [hrow'] at hs
  · simp [I₀, hr] at hrow

/-! ### A higher-arity edge -/

private def I₃ : ℕ → Set (List Term) := fun r =>
  if r = 0 then {[.const 1, .const 2, .const 3]} else ∅

/-- The query of the language `{0}`. -/
private def q0 : RPQ := ⟨(RegularExpression.char 0 : RegularExpression ℕ).matches', _, rfl⟩

example : q0.HoldsHigherArity I₃ := by
  rw [RPQ.holdsHigherArity_iff]
  refine ⟨.const 1, .const 2,
    (isTermOf_iff _ _).2 ⟨0, [.const 1, .const 2, .const 3], by simp [I₃], by simp⟩,
    (isTermOf_iff _ _).2 ⟨0, [.const 1, .const 2, .const 3], by simp [I₃], by simp⟩, ?_⟩
  rw [higherArityPathAtom_iff]
  refine ⟨[0], ?_, .cons ⟨[.const 3], by simp [I₃]⟩ (.nil _)⟩
  change [0] ∈ (RegularExpression.char 0 : RegularExpression ℕ).matches'
  rw [RegularExpression.matches'_char]
  rfl

example : ¬q0.Holds I₃ := by
  rw [RPQ.holds_iff]
  rintro ⟨s, t, -, -, hp⟩
  obtain ⟨w, hw, hpath⟩ := (pathAtom_iff _ _ _ _).1 hp
  have hw' : w = [0] := by
    change w ∈ (RegularExpression.char 0 : RegularExpression ℕ).matches' at hw
    rwa [RegularExpression.matches'_char] at hw
  subst hw'
  cases hpath with
  | cons he _ => simp [I₃] at he

/-! ### Entailment under a rule -/

/-- The rule `0(x) → ∃ z, 1(x, z)`. -/
private def T₁ : TGD := ⟨[(0, [.var 0])], [(1, [.var 0, .var 1])]⟩

/-- The database `{0(c 0)}`. -/
private def D₁ : ChaseDB := fun r => if r = 0 then {[.const 0]} else ∅

/-- The query of the language `{1}`. -/
private def q1 : RPQ := ⟨(RegularExpression.char 1 : RegularExpression ℕ).matches', _, rfl⟩

example : Entails {T₁} D₁ q1.Holds := by
  rw [entails_iff]
  intro I hI
  obtain ⟨hD, hR⟩ := hI
  have hrow : [Term.const 0] ∈ I 0 := hD 0 _ (by simp [D₁])
  obtain ⟨τ, hagree, hhead⟩ := hR T₁ rfl (fun _ => .const 0) (by
    intro a ha
    simp only [T₁, List.mem_singleton] at ha
    subst ha
    simpa [Term.subst] using hrow)
  have hτ0 : τ 0 = .const 0 :=
    (hagree 0 (by simp [T₁, Cslib.Databases.TgdEgdChase.TGD.univVars, atomVars,
      Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars])).symm
  have hedge : [Term.const 0, τ 1] ∈ I 1 := by
    have := hhead (1, [.var 0, .var 1]) (by simp [T₁])
    simpa [Term.subst, hτ0] using this
  rw [RPQ.holds_iff]
  refine ⟨.const 0, τ 1, (isTermOf_iff _ _).2 ⟨0, _, hrow, by simp⟩,
    (isTermOf_iff _ _).2 ⟨1, _, hedge, by simp⟩, ?_⟩
  rw [pathAtom_iff]
  refine ⟨[1], ?_, .cons hedge (.nil _)⟩
  change [1] ∈ (RegularExpression.char 1 : RegularExpression ℕ).matches'
  rw [RegularExpression.matches'_char]
  rfl

/-! ### Rulesets, stickiness and finite unification sets -/

example : IsRuleset {T₁} :=
  (isRuleset_iff _).2 ⟨Set.finite_singleton _, fun T hT => by
    rw [Set.mem_singleton_iff] at hT
    subst hT
    exact (isExistentialRule_iff _).2 ⟨_, rfl⟩⟩

example : Cslib.Databases.RestrictedChase.IsRule T₁ ∧ T₁.head.length ≤ 1 :=
  (isExistentialRule_iff_isRule T₁).1 ((isExistentialRule_iff _).2 ⟨_, rfl⟩)

/-- The rule `0(x, y), 1(y) → 2(y)`, whose join variable is `y`. -/
private def T₂ : TGD := ⟨[(0, [.var 0, .var 1]), (1, [.var 1])], [(2, [.var 1])]⟩

example : IsSticky {T₂} := by
  rw [isSticky_iff]
  refine ⟨fun r => if r = 2 then {0} else ∅, fun T hT => ?_⟩
  rw [Set.mem_singleton_iff] at hT
  subst hT
  refine ⟨(2, [.var 1]), rfl, fun v hv => ?_⟩
  have hv1 : v = 1 := by
    rcases hv with hc | ⟨a, ha, i, hi, -⟩
    · by_contra h
      have h1 : ¬(1 = v) := fun e => h e.symm
      simp [T₂, atomVars, Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars,
        List.count_cons, h1] at hc
      split_ifs at hc <;> omega
    · simp only [T₂, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp at hi
  subst hv1
  refine ⟨by simp, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => simp
  | n + 1, hi => simp at hi

/-- The rules `B(y, y) → C(y, y)` and `C(w, z) → D(z)`, with `B, C, D` the relations `0, 1, 2`. -/
private def T₃ : TGD := ⟨[(0, [.var 0, .var 0])], [(1, [.var 0, .var 0])]⟩

private def T₄ : TGD := ⟨[(1, [.var 0, .var 1])], [(2, [.var 1])]⟩

example : ¬IsSticky {T₃, T₄} := by
  rw [isSticky_iff]
  rintro ⟨marked, h⟩
  obtain ⟨b₃, hb₃, h₃⟩ := h T₃ (by simp)
  obtain ⟨b₄, hb₄, h₄⟩ := h T₄ (by simp)
  obtain rfl : b₃ = (1, [.var 0, .var 0]) := by simpa [T₃] using hb₃.symm
  obtain rfl : b₄ = (2, [.var 1]) := by simpa [T₄] using hb₄.symm
  have h0 : (0 : ℕ) ∈ marked 1 :=
    (h₃ 0 (Or.inl (by simp [T₃, atomVars,
      Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]))).2 0 rfl
  have hw := (h₄ 0 (Or.inr ⟨(1, [.var 0, .var 1]), by simp [T₄], 0, h0, rfl⟩)).1
  simp at hw

/-- The rules `E(u, u) → A(u)`, `A(x) → C(x, x)` and `C(w, z) → D(z)`, with `E, A, C, D` the
relations `0, 1, 2, 3`. -/
private def T₅ : TGD := ⟨[(0, [.var 0, .var 0])], [(1, [.var 0])]⟩

private def T₆ : TGD := ⟨[(1, [.var 0])], [(2, [.var 0, .var 0])]⟩

private def T₇ : TGD := ⟨[(2, [.var 0, .var 1])], [(3, [.var 1])]⟩

example : ¬IsSticky {T₅, T₆, T₇} := by
  rw [isSticky_iff]
  rintro ⟨marked, h⟩
  obtain ⟨b₅, hb₅, h₅⟩ := h T₅ (by simp)
  obtain ⟨b₆, hb₆, h₆⟩ := h T₆ (by simp)
  obtain ⟨b₇, hb₇, h₇⟩ := h T₇ (by simp)
  obtain rfl : b₅ = (1, [.var 0]) := by simpa [T₅] using hb₅.symm
  obtain rfl : b₆ = (2, [.var 0, .var 0]) := by simpa [T₆] using hb₆.symm
  obtain rfl : b₇ = (3, [.var 1]) := by simpa [T₇] using hb₇.symm
  have hA : (0 : ℕ) ∈ marked 1 :=
    (h₅ 0 (Or.inl (by simp [T₅, atomVars,
      Cslib.Databases.ConjunctiveQueries.WithConstants.Term.vars]))).2 0 rfl
  have hC : (0 : ℕ) ∈ marked 2 :=
    (h₆ 0 (Or.inr ⟨(1, [.var 0]), by simp [T₆], 0, hA, rfl⟩)).2 0 rfl
  have hw := (h₇ 0 (Or.inr ⟨(2, [.var 0, .var 1]), by simp [T₇], 0, hC, rfl⟩)).1
  simp at hw

example : IsFus ∅ := by
  rw [isFus_iff]
  intro Q
  refine ⟨Q, fun D _ a _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (entails_iff _ _ _).1 h _ ⟨fun r row hrow => hrow, fun T hT => absurd hT (by simp)⟩
  · rw [entails_iff]
    intro I hI
    obtain ⟨q, hq, σ, hhead, hbody⟩ := (holdsAt_iff _ _ _).1 h
    exact (holdsAt_iff _ _ _).2
      ⟨q, hq, σ, hhead, fun b hb => hI.1 _ _ (hbody b hb)⟩

end CSLibExtTest.Databases.ExistentialRulePathQueries
