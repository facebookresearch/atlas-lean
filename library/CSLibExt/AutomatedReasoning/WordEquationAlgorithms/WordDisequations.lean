/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Cslib.Logics.Propositional.Defs
import Mathlib.Data.List.Lex

/-!
# Eliminating a word disequation

Two unequal words differ either by a nonempty suffix on one side or by distinct
letters after a common prefix. `WordEq.disequationFormula` expresses these cases
as a finite positive formula of word equations with three fresh variables.
When the given list contains every alphabet letter, the reduction preserves the
original substitution, not just satisfiability. `WordEquationProposition.toPositive`
extends this to propositional combinations of equations, assigning witnesses
independently to distinct disequations.

## Reference

* V. Diekert, *Makanin's Algorithm for Solving Word Equations with Regular Constraints*,
  University of Stuttgart [technical report][diekert] 1998/02, §2.4, Proposition 2.8.

[diekert]:
  https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.WordEq

variable {α V : Type*}

/-- Three fresh variables: a shared prefix (or the suffix in a proper-prefix
case), then the two tails after a mismatch. They are disjoint from the old
variables by the sum type. -/
inductive DisequationSlot where
  | prefix
  | leftTail
  | rightTail
  deriving DecidableEq

/-- Rename the variables of an ordinary word equation, leaving its letters fixed. -/
def renameVariables {W : Type*} (e : WordEq α V) (f : V → W) : WordEq α W :=
  ⟨e.lhs.map (Sum.map id f), e.rhs.map (Sum.map id f)⟩

private theorem evalWord_map {W : Type*} (f : V → W) (τ : W → List α)
    (w : List (α ⊕ V)) :
    evalWord τ (w.map (Sum.map id f)) = evalWord (τ ∘ f) w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [evalWord] at ih
    cases s <;> simp [evalWord, ih, Function.comp_apply]

@[simp] theorem satisfies_renameVariables {W : Type*} (e : WordEq α V) (f : V → W)
    (τ : W → List α) : (e.renameVariables f).Satisfies τ ↔ e.Satisfies (τ ∘ f) := by
  simp only [renameVariables, WordEq.Satisfies, evalWord_map]

/-- Evaluating a concatenation gives the concatenation of the two evaluations. -/
@[local simp] theorem evalWord_append (τ : V → List α) (u v : List (α ⊕ V)) :
    evalWord τ (u ++ v) = evalWord τ u ++ evalWord τ v :=
  List.flatMap_append

@[simp] private theorem evalWord_letter (τ : V → List α) (a : α) (w : List (α ⊕ V)) :
    evalWord τ (.inl a :: w) = a :: evalWord τ w := by
  simp [evalWord]

@[simp] private theorem evalWord_variable (τ : V → List α) (v : V) (w : List (α ⊕ V)) :
    evalWord τ (.inr v :: w) = τ v ++ evalWord τ w := by
  simp [evalWord]

@[simp] private theorem evalWord_empty (τ : V → List α) : evalWord τ [] = [] := rfl

/-- The positive disequation formula with the three witness slots interpreted
as variables in the ambient variable type. -/
def disequationFormulaAt [DecidableEq α] (e : WordEq α V) (letters : List α)
    (slot : DisequationSlot → V) : Formula α V :=
  let l := e.lhs
  let r := e.rhs
  let x : α ⊕ V := .inr (slot .prefix)
  let y : α ⊕ V := .inr (slot .leftTail)
  let z : α ⊕ V := .inr (slot .rightTail)
  .or (orChain (letters.map fun a =>
    .or (WordEq.toFormula ⟨l, r ++ [.inl a, x]⟩) (WordEq.toFormula ⟨r, l ++ [.inl a, x]⟩)))
    (orChain (letters.flatMap fun a =>
      (letters.filter fun b => decide (a ≠ b)).map fun b =>
        .and (WordEq.toFormula ⟨l, [x, .inl a, y]⟩) (WordEq.toFormula ⟨r, [x, .inl b, z]⟩)))

/-- The positive word-equation formula for `e.lhs ≠ e.rhs` over the listed
alphabet. It tries both proper-prefix directions and every ordered pair of
distinct letters, using three variables disjoint from the original variables. -/
def disequationFormula [DecidableEq α] (e : WordEq α V) (letters : List α) :
    Formula α (V ⊕ DisequationSlot) :=
  (e.renameVariables Sum.inl).disequationFormulaAt letters Sum.inr

private theorem sat_disequationFormulaAt [DecidableEq α] (e : WordEq α V)
    {letters : List α} (complete : ∀ a, a ∈ letters) (τ : V → List α)
    (slot : DisequationSlot → V) :
    let u := evalWord τ e.lhs
    let v := evalWord τ e.rhs
    let x := τ (slot .prefix)
    let y := τ (slot .leftTail)
    let z := τ (slot .rightTail)
    Sat τ (e.disequationFormulaAt letters slot) ↔
      (∃ a, u = v ++ a :: x ∨ v = u ++ a :: x) ∨
        ∃ a b, a ≠ b ∧ u = x ++ a :: y ∧ v = x ++ b :: z := by
  simp only [disequationFormulaAt, sat_or, sat_orChain, List.mem_map, List.mem_flatMap,
    List.mem_filter, complete, true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨_, ⟨a, rfl⟩, h⟩ | ⟨_, ⟨a, b, hab, rfl⟩, h⟩)
    · exact Or.inl ⟨a, by simpa [WordEq.Satisfies] using h⟩
    · exact Or.inr ⟨a, b, hab, by simpa [WordEq.Satisfies] using h⟩
  · rintro (⟨a, h⟩ | ⟨a, b, hab, h⟩)
    · exact Or.inl ⟨_, ⟨a, rfl⟩, by simpa [WordEq.Satisfies] using h⟩
    · exact Or.inr ⟨_, ⟨a, b, hab, rfl⟩, by simpa [WordEq.Satisfies] using h⟩

private theorem sat_disequationFormula [DecidableEq α] (e : WordEq α V)
    {letters : List α} (complete : ∀ a, a ∈ letters) (τ : V ⊕ DisequationSlot → List α) :
    let u := evalWord (τ ∘ Sum.inl) e.lhs
    let v := evalWord (τ ∘ Sum.inl) e.rhs
    let x := τ (.inr .prefix)
    let y := τ (.inr .leftTail)
    let z := τ (.inr .rightTail)
    Sat τ (e.disequationFormula letters) ↔
      (∃ a, u = v ++ a :: x ∨ v = u ++ a :: x) ∨
        ∃ a b, a ≠ b ∧ u = x ++ a :: y ∧ v = x ++ b :: z := by
  simpa only [disequationFormula, renameVariables, evalWord_map] using
    sat_disequationFormulaAt (e.renameVariables Sum.inl) complete τ Sum.inr

private theorem split_lex {u v : List α} (h : List.Lex (· ≠ ·) u v) :
    (∃ a t, v = u ++ a :: t) ∨
      ∃ p a b s t, a ≠ b ∧ u = p ++ a :: s ∧ v = p ++ b :: t := by
  induction h with
  | @nil a t => exact Or.inl ⟨a, t, rfl⟩
  | @rel a s b t hab => exact Or.inr ⟨[], a, b, s, t, hab, rfl, rfl⟩
  | @cons a _ _ _ ih =>
    rcases ih with (⟨b, t, rfl⟩ | ⟨p, b, c, s, t, hbc, rfl, rfl⟩)
    · exact Or.inl ⟨b, t, rfl⟩
    · exact Or.inr ⟨a :: p, b, c, s, t, hbc, rfl, rfl⟩

private theorem split_ne {u v : List α} (h : u ≠ v) :
    (∃ a t, u = v ++ a :: t ∨ v = u ++ a :: t) ∨
      ∃ p a b s t, a ≠ b ∧ u = p ++ a :: s ∧ v = p ++ b :: t := by
  rcases Nat.le_total u.length v.length with hlen | hlen
  · rcases split_lex ((List.Lex.ne_iff hlen).mpr h) with (⟨a, t, hv⟩ | hdiff)
    · exact Or.inl ⟨a, t, Or.inr hv⟩
    · exact Or.inr hdiff
  · rcases split_lex ((List.Lex.ne_iff hlen).mpr h.symm) with
      (⟨a, t, hu⟩ | ⟨p, a, b, s, t, hab, hv, hu⟩)
    · exact Or.inl ⟨a, t, Or.inl hu⟩
    · exact Or.inr ⟨p, b, a, t, s, hab.symm, hu, hv⟩

private def assign (x y z : List α) : DisequationSlot → List α
  | .prefix => x
  | .leftTail => y
  | .rightTail => z

/-- If `letters` lists every alphabet letter, a substitution violates the
equation exactly when it extends to the three fresh variables and satisfies
the positive formula. -/
theorem not_satisfies_iff_exists_sat_disequationFormula [DecidableEq α]
    (e : WordEq α V) (σ : V → List α) {letters : List α} (complete : ∀ a, a ∈ letters) :
    ¬e.Satisfies σ ↔ ∃ τ : V ⊕ DisequationSlot → List α,
      (∀ v, τ (.inl v) = σ v) ∧ Sat τ (e.disequationFormula letters) := by
  constructor
  · intro h
    rcases split_ne h with (⟨a, t, ht⟩ | ⟨p, a, b, s, t, hab, hu, hv⟩)
    · refine ⟨Sum.elim σ (assign t [] []), fun _ => rfl, ?_⟩
      exact (sat_disequationFormula e complete _).mpr (Or.inl ⟨a, ht⟩)
    · refine ⟨Sum.elim σ (assign p s t), fun _ => rfl, ?_⟩
      exact (sat_disequationFormula e complete _).mpr (Or.inr ⟨a, b, hab, hu, hv⟩)
  · rintro ⟨τ, hτ, h⟩ he
    have hσ : τ ∘ Sum.inl = σ := funext hτ
    have hc := (sat_disequationFormula e complete τ).mp h
    rw [hσ] at hc
    change evalWord σ e.lhs = evalWord σ e.rhs at he
    rcases hc with (⟨a, h | h⟩ | ⟨a, b, hab, hl, hr⟩)
    · rw [he] at h
      simp at h
    · rw [← he] at h
      simp at h
    · rw [hl, hr] at he
      exact hab (List.cons.inj ((List.append_right_inj _).mp he)).1

/-- If `letters` lists every alphabet letter, the disequation has a solution
exactly when the positive formula over the extended variables has a solution. -/
theorem exists_not_satisfies_iff_exists_sat_disequationFormula [DecidableEq α]
    (e : WordEq α V) {letters : List α} (complete : ∀ a, a ∈ letters) :
    (∃ σ, ¬e.Satisfies σ) ↔ ∃ τ, Sat τ (e.disequationFormula letters) := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨τ, _, hs⟩ := (e.not_satisfies_iff_exists_sat_disequationFormula σ complete).mp h
    exact ⟨τ, hs⟩
  · rintro ⟨τ, h⟩
    exact ⟨τ ∘ Sum.inl, (e.not_satisfies_iff_exists_sat_disequationFormula _ complete).mpr
      ⟨τ, fun _ => rfl, h⟩⟩

private theorem sat_renamed_disequation [DecidableEq α] {W : Type*} (e : WordEq α V)
    {letters : List α} (complete : ∀ a, a ∈ letters) (τ : W → List α)
    (f : V → W) (slot : DisequationSlot → W) :
    Sat τ ((e.renameVariables f).disequationFormulaAt letters slot) ↔
      Sat (Sum.elim (τ ∘ f) (τ ∘ slot)) (e.disequationFormula letters) := by
  refine (sat_disequationFormulaAt (e.renameVariables f) complete τ slot).trans ?_
  have restrict : Sum.elim (τ ∘ f) (τ ∘ slot) ∘ Sum.inl = τ ∘ f := funext fun _ => rfl
  simpa only [renameVariables, evalWord_map, restrict, Sum.elim_inr, Function.comp_apply] using
    (sat_disequationFormula e complete (Sum.elim (τ ∘ f) (τ ∘ slot))).symm

end Cslib.AutomatedReasoning.StringConstraints.WordEq

namespace Cslib.AutomatedReasoning.StringConstraints.WordEquationProposition

open Cslib.Logic.PL
open WordEq

variable {α V : Type*}

/-- Interpret a propositional combination of word equations under a single
substitution of the original variables. -/
def Holds (σ : V → List α) : Proposition (WordEq α V) → Prop
  | .atom e => e.Satisfies σ
  | .falsum => False
  | .and p q => Holds σ p ∧ Holds σ q
  | .or p q => Holds σ p ∨ Holds σ q
  | .imp p q => Holds σ p → Holds σ q

/-- Extra variables are indexed by the equation and its witness slot, so
distinct disequations cannot constrain the same witnesses. Repeated copies
of the same disequation may share witnesses under a fixed substitution. -/
abbrev ExtendedVars (α V : Type*) := V ⊕ (WordEq α V × DisequationSlot)

/-- Translate a proposition (positive polarity) or its negation (negative
polarity) into a positive formula. A negative atom uses the listed letters
for the disequation reduction; the other connectives propagate polarity. -/
def toPositiveWithPolarity [DecidableEq α] (letters : List α) :
    Proposition (WordEq α V) → Bool → Formula α (ExtendedVars α V)
  | .atom e, true => (e.renameVariables Sum.inl).toFormula
  | .atom e, false => (e.renameVariables Sum.inl).disequationFormulaAt letters
      (fun s => .inr (e, s))
  | .falsum, true => .false
  | .falsum, false => .true
  | .and p q, true => .and (toPositiveWithPolarity letters p true)
      (toPositiveWithPolarity letters q true)
  | .and p q, false => .or (toPositiveWithPolarity letters p false)
      (toPositiveWithPolarity letters q false)
  | .or p q, true => .or (toPositiveWithPolarity letters p true)
      (toPositiveWithPolarity letters q true)
  | .or p q, false => .and (toPositiveWithPolarity letters p false)
      (toPositiveWithPolarity letters q false)
  | .imp p q, true => .or (toPositiveWithPolarity letters p false)
      (toPositiveWithPolarity letters q true)
  | .imp p q, false => .and (toPositiveWithPolarity letters p true)
      (toPositiveWithPolarity letters q false)

/-- Translate a proposition into a positive combination of word equations.
The two formulas are equisatisfiable when `letters` lists every alphabet letter. -/
def toPositive [DecidableEq α] (letters : List α) (p : Proposition (WordEq α V)) :
    Formula α (ExtendedVars α V) := toPositiveWithPolarity letters p true

private def SignedHolds (σ : V → List α) (p : Proposition (WordEq α V)) : Bool → Prop
  | true => Holds σ p
  | false => ¬Holds σ p

private def Controls (good reduced source : Prop) : Prop :=
  (reduced → source) ∧ (good → source → reduced)

private theorem controls_and {g a b p q : Prop} (hp : Controls g a p) (hq : Controls g b q) :
    Controls g (a ∧ b) (p ∧ q) := by
  unfold Controls at *
  tauto

private theorem controls_or {g a b p q : Prop} (hp : Controls g a p) (hq : Controls g b q) :
    Controls g (a ∨ b) (p ∨ q) := by
  unfold Controls at *
  tauto

private theorem controls_not_and {g a b p q : Prop}
    (hp : Controls g a (¬p)) (hq : Controls g b (¬q)) : Controls g (a ∨ b) (¬(p ∧ q)) := by
  classical
  unfold Controls at *
  tauto

private theorem controls_not_or {g a b p q : Prop}
    (hp : Controls g a (¬p)) (hq : Controls g b (¬q)) : Controls g (a ∧ b) (¬(p ∨ q)) := by
  unfold Controls at *
  tauto

private theorem controls_imp {g a b p q : Prop}
    (hp : Controls g a (¬p)) (hq : Controls g b q) : Controls g (a ∨ b) (p → q) := by
  classical
  unfold Controls at *
  tauto

private theorem controls_not_imp {g a b p q : Prop}
    (hp : Controls g a p) (hq : Controls g b (¬q)) : Controls g (a ∧ b) (¬(p → q)) := by
  classical
  unfold Controls at *
  tauto

private theorem sat_positive_spec [DecidableEq α] (p : Proposition (WordEq α V))
    {letters : List α} (complete : ∀ a, a ∈ letters) (τ : ExtendedVars α V → List α)
    (polarity : Bool) :
    Controls (∀ e, ¬e.Satisfies (τ ∘ Sum.inl) →
      Sat τ (toPositiveWithPolarity letters (.atom e) false))
      (Sat τ (toPositiveWithPolarity letters p polarity))
      (SignedHolds (τ ∘ Sum.inl) p polarity) := by
  induction p generalizing polarity with
  | atom e =>
    cases polarity with
    | false =>
      refine ⟨fun h => ?_, fun good => good e⟩
      exact (e.not_satisfies_iff_exists_sat_disequationFormula _ complete).mpr
        ⟨_, fun _ => rfl, (sat_renamed_disequation e complete τ Sum.inl _).mp h⟩
    | true => simp [Controls, toPositiveWithPolarity, SignedHolds, Holds]
  | falsum => cases polarity <;> simp [Controls, toPositiveWithPolarity, SignedHolds, Holds]
  | and p q hp hq =>
    cases polarity
    · simp only [toPositiveWithPolarity, SignedHolds, Holds, sat_or]
      exact controls_not_and (hp false) (hq false)
    · simp only [toPositiveWithPolarity, SignedHolds, Holds, sat_and]
      exact controls_and (hp true) (hq true)
  | or p q hp hq =>
    cases polarity
    · simp only [toPositiveWithPolarity, SignedHolds, Holds, sat_and]
      exact controls_not_or (hp false) (hq false)
    · simp only [toPositiveWithPolarity, SignedHolds, Holds, sat_or]
      exact controls_or (hp true) (hq true)
  | imp p q hp hq =>
    cases polarity
    · simp only [toPositiveWithPolarity, SignedHolds, Holds, sat_and]
      exact controls_not_imp (hp true) (hq false)
    · simp only [toPositiveWithPolarity, SignedHolds, Holds, sat_or]
      exact controls_imp (hp false) (hq true)

/-- If `letters` lists every alphabet letter, a substitution satisfies a
proposition of word equations exactly when it extends to a substitution
satisfying the translated positive formula. -/
theorem holds_iff_exists_sat_toPositive [DecidableEq α] (p : Proposition (WordEq α V))
    (σ : V → List α) {letters : List α} (complete : ∀ a, a ∈ letters) :
    Holds σ p ↔ ∃ τ : ExtendedVars α V → List α, (∀ v, τ (.inl v) = σ v) ∧
      Sat τ (toPositive letters p) := by
  classical
  constructor
  · intro h
    have witnesses : ∀ e : WordEq α V, ∃ w : DisequationSlot → List α,
        ¬e.Satisfies σ → Sat (Sum.elim σ w) (e.disequationFormula letters) := by
      intro e
      by_cases he : e.Satisfies σ
      · exact ⟨fun _ => [], fun hn => (hn he).elim⟩
      · obtain ⟨ρ, hρ, hs⟩ := (e.not_satisfies_iff_exists_sat_disequationFormula σ complete).mp he
        refine ⟨ρ ∘ Sum.inr, fun _ => ?_⟩
        have heq : Sum.elim σ (ρ ∘ Sum.inr) = ρ := by
          funext v
          cases v with
          | inl v => exact (hρ v).symm
          | inr _ => rfl
        rw [heq]
        exact hs
    choose w hw using witnesses
    let τ : ExtendedVars α V → List α := Sum.elim σ (fun s => w s.1 s.2)
    refine ⟨τ, fun _ => rfl, (sat_positive_spec p complete τ true).2 (fun e he => ?_) h⟩
    exact (sat_renamed_disequation e complete τ Sum.inl (fun s => .inr (e, s))).mpr (hw e he)
  · rintro ⟨τ, hτ, h⟩
    have hr : Holds (τ ∘ Sum.inl) p := (sat_positive_spec p complete τ true).1 h
    simpa only [show τ ∘ Sum.inl = σ from funext hτ] using hr

/-- **Elimination of word disequations.** Let `letters` list every letter of the alphabet. For
each word equation `e`, the disequation has a solution exactly when the positive formula
`WordEq.disequationFormula letters e`, over the original variables and three fresh ones, has a
solution; and every propositional combination `p` of word equations has a solution exactly when
the positive formula `toPositive letters p` over `ExtendedVars α V` has a solution.

Source: V. Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints",
Report 1998/02, Universität Stuttgart (1998), §2.4, Proposition 2.8; with minor modifications,
Chapter 12 of M. Lothaire, Algebraic Combinatorics on Words, Cambridge University Press (2002),
pp. 387–442, https://doi.org/10.1017/CBO9781107326019.013. -/
theorem word_disequation_elimination [DecidableEq α] (letters : List α)
    (complete : ∀ a : α, a ∈ letters) :
    (∀ e : WordEq α V,
      (∃ σ : V → List α, ¬e.Satisfies σ) ↔
        ∃ τ : V ⊕ WordEq.DisequationSlot → List α, Sat τ (e.disequationFormula letters)) ∧
    (∀ p : Proposition (WordEq α V),
      (∃ σ : V → List α, Holds σ p) ↔
        ∃ τ : ExtendedVars α V → List α, Sat τ (toPositive letters p)) := by
  refine ⟨fun e => WordEq.exists_not_satisfies_iff_exists_sat_disequationFormula e complete,
    fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨σ, h⟩
    obtain ⟨τ, -, hτ⟩ := (holds_iff_exists_sat_toPositive p σ complete).mp h
    exact ⟨τ, hτ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨fun v => τ (.inl v),
      (holds_iff_exists_sat_toPositive p _ complete).mpr ⟨τ, fun _ => rfl, hτ⟩⟩

end Cslib.AutomatedReasoning.StringConstraints.WordEquationProposition
