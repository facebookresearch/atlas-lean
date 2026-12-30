/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Logic.Relation
import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.WordDisequations

/-!
# Exposing variable boundaries in recompression

A view splits a substitution image into a prefix and a suffix to be written as
letters in the equation and a middle to be retained as the new image.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

abbrev Letter (α : Type*) := α ⊕ ℕ

/-- A positive factor at a specified position in the evaluated word. -/
def Occurrence {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  u ≠ [] ∧ u <+: (evalWord σ w).drop p

def Explicit {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  Occurrence σ w u p ∧ ∃ i, u.map Sum.inl <+: w.drop i ∧
    p = (evalWord σ (w.take i)).length

def Implicit {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  Occurrence σ w u p ∧ ∃ i v k, w[i]? = some (Sum.inr v) ∧
    u <+: (σ v).drop k ∧ p = (evalWord σ (w.take i)).length + k

def Crossing {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (u : List α) (p : ℕ) : Prop :=
  Occurrence σ w u p ∧ ¬ Explicit σ w u p ∧ ¬ Implicit σ w u p

def CrossingFactor {α V : Type*} (e : WordEq α V) (σ : V → List α)
    (u : List α) : Prop :=
  ∃ p, Crossing σ e.lhs u p ∨ Crossing σ e.rhs u p

def CrossingPair {α V : Type*} (e : WordEq α V) (σ : V → List α)
    (a b : α) : Prop := a ≠ b ∧ CrossingFactor e σ [a, b]

def CrossingBlock {α V : Type*} (e : WordEq α V) (σ : V → List α)
    (a : α) : Prop := CrossingFactor e σ [a, a]

def MaximalBlock {α V : Type*} (σ : V → List α) (w : List (α ⊕ V))
    (a : α) (p l : ℕ) : Prop :=
  0 < l ∧ Occurrence σ w (List.replicate l a) p ∧
    (p = 0 ∨ (evalWord σ w)[p - 1]? ≠ some a) ∧
    (evalWord σ w)[p + l]? ≠ some a

def Fresh {α V : Type*} (e : WordEq α V) (a : α) : Prop :=
  Sum.inl a ∉ e.lhs ++ e.rhs

/-- A state of the recompression machine: the current equation over the original letters and the
numbered fresh letters, the current substitution, and the list of productions, where production
number `i` defines the fresh letter $\mathrm{Sum.inr}\ i$. -/
structure State (α V : Type*) where
  equation : WordEq (Letter α) V
  subst : V → List (Letter α)
  rules : List (List (Letter α))

def Earlier {α : Type*} (n : ℕ) : Letter α → Prop
  | .inl _ => True
  | .inr i => i < n

def Valid {α V : Type*} (s : State α V) : Prop :=
  s.equation.NonerasingSolution s.subst ∧
    (∀ a, Sum.inl a ∈ s.equation.lhs ++ s.equation.rhs → Earlier s.rules.length a) ∧
    (∀ v a, a ∈ s.subst v → Earlier s.rules.length a) ∧
    (∀ i r, s.rules[i]? = some r → 2 ≤ r.length ∧ ∀ a ∈ r, Earlier i a)

def Initial {α V : Type*} (e : WordEq α V) (σ : V → List α) : State α V :=
  ⟨⟨e.lhs.map (Sum.map Sum.inl id), e.rhs.map (Sum.map Sum.inl id)⟩,
    fun v => (σ v).map Sum.inl, []⟩

def Expansions {α : Type*} (rules : List (List (Letter α))) : List (List α) :=
  rules.foldl (fun ws r => ws ++
    [r.flatMap (Sum.elim (fun a => [a]) (fun i => ws[i]?.getD []))]) []

def Decode {α : Type*} (rules : List (List (Letter α))) (w : List (Letter α)) :
    List α :=
  w.flatMap (Sum.elim (fun a => [a]) (fun i => (Expansions rules)[i]?.getD []))

/-- An exposed prefix, residual variable image, and exposed suffix. -/
abbrev View (α : Type*) := List α × List α × List α

def CutView {α : Type*} [DecidableEq α] (w : List α) : View α :=
  match w.head? with
  | none => ([], [], [])
  | some a =>
    let p := w.takeWhile (· == a)
    let rest := w.drop p.length
    let q := match rest.getLast? with
      | none => []
      | some b => (rest.reverse.takeWhile (· == b)).reverse
    (p, rest.take (rest.length - q.length), q)

def PopView {α : Type*} [DecidableEq α] (L R : Finset α) (w : List α) : View α :=
  let p := match w.head? with
    | some b => if b ∈ R then [b] else []
    | none => []
  let rest := w.drop p.length
  let q := match rest.getLast? with
    | some a => if a ∈ L then [a] else []
    | none => []
  (p, rest.take (rest.length - q.length), q)

def Expose {α V : Type*} (s : State α V) (f : V → View (Letter α)) : State α V :=
  let word := fun w => w.flatMap (Sum.elim (fun a => [Sum.inl a]) (fun v =>
    (f v).1.map Sum.inl ++
      (if (f v).2.1.isEmpty then [] else [Sum.inr v]) ++ (f v).2.2.map Sum.inl))
  ⟨⟨word s.equation.lhs, word s.equation.rhs⟩, fun v => (f v).2.1, s.rules⟩

def Cut {α V : Type*} [DecidableEq α] (s : State α V) : State α V :=
  Expose s (fun v => CutView (s.subst v))

def Pop {α V : Type*} [DecidableEq α] (L R : Finset (Letter α))
    (s : State α V) : State α V := Expose s (fun v => PopView L R (s.subst v))

variable {α V : Type*}

/-- Evaluation fixes literal words by `List.flatMap_map` and `List.flatMap_pure_eq_map`. -/
theorem eval_letters (σ : V → List α) (u : List α) :
    evalWord σ (u.map Sum.inl) = u := by
  simpa only [evalWord, List.flatMap_map, List.map_id] using! List.flatMap_pure_eq_map id u

private def exposeSymbol (f : V → View α) : α ⊕ V → List (α ⊕ V) :=
  Sum.elim (fun a => [Sum.inl a]) (fun v =>
    (f v).1.map Sum.inl ++
      (if (f v).2.1.isEmpty then [] else [Sum.inr v]) ++ (f v).2.2.map Sum.inl)

private theorem eval_exposed (σ : V → List α) (f : V → View α)
    (h : ∀ v, (f v).1 ++ (f v).2.1 ++ (f v).2.2 = σ v) (w : List (α ⊕ V)) :
    evalWord (fun v => (f v).2.1) (w.flatMap (exposeSymbol f)) = evalWord σ w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, WordEq.evalWord_append, ih]
    unfold evalWord
    rw [List.flatMap_cons]
    congr 1
    cases x with
    | inl a => rfl
    | inr v =>
      have hm : evalWord (fun v => (f v).2.1)
          (if (f v).2.1.isEmpty then [] else [Sum.inr v]) = (f v).2.1 := by
        split
        · next he => exact (List.isEmpty_iff.mp he).symm
        · simp [evalWord]
      change evalWord _ ((f v).1.map Sum.inl ++ _ ++ (f v).2.2.map Sum.inl) = σ v
      rw [WordEq.evalWord_append, WordEq.evalWord_append, eval_letters, eval_letters, hm, h]

private theorem mem_exposed (f : V → View α) (w : List (α ⊕ V)) (v : V) :
    Sum.inr v ∈ w.flatMap (exposeSymbol f) ↔ Sum.inr v ∈ w ∧ (f v).2.1 ≠ [] := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a | x, hx, hv⟩
    · simp [exposeSymbol] at hv
    · by_cases he : (f x).2.1 = []
      · simp [exposeSymbol, he] at hv
      · have h : v = x := by simpa [exposeSymbol, he] using hv
        exact h.symm ▸ And.intro hx he
  · rintro ⟨hv, he⟩
    exact ⟨.inr v, hv, by simp [exposeSymbol, he]⟩

private theorem expose_valid (s : State α V) (f : V → View (Letter α)) (hs : Valid s)
    (h : ∀ v, (f v).1 ++ (f v).2.1 ++ (f v).2.2 = s.subst v) :
    Valid (Expose s f) ∧
      evalWord (Expose s f).subst (Expose s f).equation.lhs = evalWord s.subst s.equation.lhs := by
  have he := eval_exposed s.subst f h
  have hold (v : V) (a : Letter α)
      (ha : a ∈ (f v).1 ∨ a ∈ (f v).2.1 ∨ a ∈ (f v).2.2) : Earlier s.rules.length a := by
    apply hs.2.2.1 v
    rw [← h v]
    simpa only [List.mem_append, or_assoc] using ha
  let w := s.equation.lhs ++ s.equation.rhs
  have hw : (Expose s f).equation.lhs ++ (Expose s f).equation.rhs =
      w.flatMap (exposeSymbol f) := List.flatMap_append.symm
  refine ⟨⟨⟨(he _).trans (hs.1.1.trans (he _).symm), ?_⟩, ?_, ?_, hs.2.2.2⟩, he _⟩
  · intro v
    unfold WordEq.Occurs
    rw [hw, mem_exposed]
    change (f v).2.1 ≠ [] ↔ _
    exact ⟨fun hn => ⟨(hs.1.2 v).mp (by rw [← h v]; simp [hn]), hn⟩, And.right⟩
  · intro a ha
    rw [hw, List.mem_flatMap] at ha
    obtain ⟨b | v, hx, hb⟩ := ha
    · have he : a = b := by simpa [exposeSymbol] using hb
      subst b
      exact hs.2.1 a hx
    · apply hold v
      simp only [exposeSymbol, Sum.elim_inr] at hb
      split at hb <;> simp at hb <;>
        exact hb.elim (fun ha => .inl ha) (fun ha => .inr (.inr ha))
  · exact fun v a ha => hold v a (.inr (.inl ha))

/-- A protected boundary has an exposed neighbor whenever the remaining image could
participate in a crossing occurrence of the given pair. -/
private def Guard (a b : α) (u : View α) : Prop :=
  (u.2.1.head? = some b → ∃ c, u.1.getLast? = some c ∧ c ≠ a) ∧
  (u.2.1.getLast? = some a → ∃ c, u.2.2.head? = some c ∧ c ≠ b)

private theorem trim {u q : List α} (h : ∃ t, u = t ++ q) :
    u.take (u.length - q.length) ++ q = u := by
  obtain ⟨t, rfl⟩ := h
  simp

private theorem head_of_append {u v : List α} {b : α} (h : u.head? = some b) :
    (u ++ v).head? = some b := by simp [List.head?_append, h]

private theorem cut_guard [DecidableEq α] (w : List α) (a : α) (hw : w.head? = some a) :
    let p := w.takeWhile (· == a)
    let t := w.drop p.length
    p ++ t = w ∧ p.getLast? = some a ∧ t.head? ≠ some a := by
  have ht := List.takeWhile_append_dropWhile (p := fun x => x == a) (l := w)
  have hd : w.drop (w.takeWhile (· == a)).length = w.dropWhile (· == a) := by
    conv => lhs; arg 2; rw [← ht]
    rw [List.drop_left]
  dsimp only
  rw [hd]
  refine ⟨ht, ?_, ?_⟩
  · have hn : (w.takeWhile (· == a)).head? = some a := by simp [List.head?_takeWhile, hw]
    cases he : (w.takeWhile (· == a)).getLast? with
    | none => rw [List.getLast?_eq_none_iff.mp he] at hn; contradiction
    | some b =>
      obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp he
      have hall := List.all_takeWhile (l := w) (p := fun x => x == a)
      rw [hu] at hall
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq] at hall
      exact congrArg some hall.2
  · intro he
    have h := List.head?_dropWhile_not (fun x => x == a) w
    rw [he] at h
    simp at h

private theorem cut_spec [DecidableEq α] (w : List α) :
    let u := CutView w
    u.1 ++ u.2.1 ++ u.2.2 = w ∧ ∀ a, Guard a a u := by
  cases hw : w.head? with
  | none =>
    rw [List.head?_eq_none_iff.mp hw]
    simp [CutView, Guard]
  | some b =>
    obtain ⟨hs, hp, hn⟩ := cut_guard w b hw
    simp only [CutView, hw, List.append_assoc]
    generalize w.takeWhile (· == b) = p at *
    generalize w.drop p.length = t at *
    cases ht : t.getLast? with
    | none =>
      have ht0 := List.getLast?_eq_none_iff.mp ht
      subst t
      simp [Guard, hs.symm]
    | some c =>
      dsimp only
      have hc : t.reverse.head? = some c := by simpa using ht
      obtain ⟨he, hq, hm⟩ := cut_guard t.reverse c hc
      have hr := congrArg List.reverse he
      rw [List.reverse_append, List.reverse_reverse] at hr
      generalize t.reverse.takeWhile (· == c) = q at *
      generalize t.reverse.drop q.length = m at *
      have hm' : t.take (t.length - q.reverse.length) = m.reverse := by
        rw [← hr]; simp
      simp only [hm', hr, hs, true_and]
      intro a
      constructor
      · intro ha
        refine ⟨b, hp, ?_⟩
        rintro rfl
        apply hn
        rw [← hr]
        exact head_of_append ha
      · intro ha
        refine ⟨c, by simpa using hq, ?_⟩
        rintro rfl
        exact hm (by simpa using ha)

private theorem pop_spec [DecidableEq α] (L R : Finset α) (w : List α) (hd : Disjoint L R) :
    let u := PopView L R w
    u.1 ++ u.2.1 ++ u.2.2 = w ∧ ∀ a ∈ L, ∀ b ∈ R, Guard a b u := by
  let p := match w.head? with
    | some b => if b ∈ R then [b] else []
    | none => []
  let t := w.drop p.length
  have front : p ++ t = w ∧ ∀ b ∈ R, t.head? = some b → ∃ c ∈ R, p.getLast? = some c := by
    unfold t p
    cases w with
    | nil => simp
    | cons x w =>
      by_cases hx : x ∈ R
      · simp [hx]
      · simp [hx]
  let q := match t.getLast? with
    | some a => if a ∈ L then [a] else []
    | none => []
  let m := t.take (t.length - q.length)
  have back : m ++ q = t ∧ ∀ a ∈ L, m.getLast? = some a → ∃ c ∈ L, q.head? = some c := by
    unfold m q
    cases ht : t.getLast? with
    | none => simp [ht]
    | some x =>
      by_cases hx : x ∈ L
      · simp only [hx, ↓reduceIte]
        exact ⟨trim (List.getLast?_eq_some_iff.mp ht), fun _ _ _ => ⟨x, hx, rfl⟩⟩
      · simp [hx, ht]
  change p ++ m ++ q = w ∧ ∀ a ∈ L, ∀ b ∈ R, Guard a b (p, m, q)
  refine ⟨by rw [List.append_assoc, back.1, front.1], ?_⟩
  intro a ha b hb
  constructor
  · intro he
    obtain ⟨c, hc, h⟩ := front.2 b hb (by rw [← back.1]; exact head_of_append he)
    exact ⟨c, h, fun e => Finset.disjoint_left.mp hd (e ▸ ha) hc⟩
  · intro he
    obtain ⟨c, hc, h⟩ := back.2 a ha he
    exact ⟨c, h, fun e => Finset.disjoint_left.mp hd hc (e ▸ hb)⟩

private abbrev imageOf (σ : V → List α) := Sum.elim (fun a : α => [a]) σ

private theorem eval_cons (σ : V → List α) (x : α ⊕ V) (w : List (α ⊕ V)) :
    evalWord σ (x :: w) = imageOf σ x ++ evalWord σ w := List.flatMap_cons

private theorem shift_crossing (σ : V → List α) (x : α ⊕ V) (w : List (α ⊕ V))
    (a b : α) (p : ℕ) :
    Crossing σ (x :: w) [a, b] ((imageOf σ x).length + p) ↔ Crossing σ w [a, b] p := by
  have ho : Occurrence σ (x :: w) [a, b] ((imageOf σ x).length + p) ↔
      Occurrence σ w [a, b] p := by
    rw [Occurrence, Occurrence, eval_cons, ← List.drop_drop, List.drop_left]
  unfold Crossing Explicit Implicit
  rw [ho]
  have he : (∃ i, [a, b].map Sum.inl <+: (x :: w).drop i ∧
      (imageOf σ x).length + p = (evalWord σ ((x :: w).take i)).length) ↔
      ∃ i, [a, b].map Sum.inl <+: w.drop i ∧ p = (evalWord σ (w.take i)).length := by
    constructor
    · rintro ⟨_ | i, hi, hp⟩
      · simp only [List.map_cons, List.map_nil, List.drop_zero, List.cons_prefix_cons] at hi
        rw [← hi.1] at hp
        simp [imageOf, evalWord] at hp
      · exact ⟨i, hi, by simpa only [List.take_succ_cons, eval_cons, List.length_append,
          Nat.add_left_cancel_iff] using hp⟩
    · rintro ⟨i, hi, hp⟩
      exact ⟨i+1, hi, by rw [List.take_succ_cons, eval_cons, List.length_append, hp]⟩
  rw [he]
  refine and_congr_right' (and_congr_right' (not_congr (and_congr_right' ?_)))
  constructor
  · rintro ⟨_ | i, v, k, hi, hv, hp⟩
    · simp at hi
      subst x
      have hl := hv.length_le
      simp [imageOf, evalWord] at hp
      simp at hl
      omega
    · refine ⟨i, v, k, hi, hv, ?_⟩
      rw [List.take_succ_cons, eval_cons, List.length_append] at hp
      omega
  · rintro ⟨i, v, k, hi, hv, hp⟩
    exact ⟨i+1, v, k, hi, hv, by rw [List.take_succ_cons, eval_cons, List.length_append, hp,
      Nat.add_assoc]⟩

private theorem boundary_crossing (σ : V → List α) (x : α ⊕ V) (w : List (α ⊕ V))
    (a b : α) (p : ℕ) (hp : (imageOf σ x).length = p + 1) :
    Crossing σ (x :: w) [a, b] p ↔
      (imageOf σ x).getLast? = some a ∧ (evalWord σ w).head? = some b ∧
        ¬ (x = Sum.inl a ∧ w.head? = some (Sum.inl b)) := by
  have ho : Occurrence σ (x :: w) [a, b] p ↔
      (imageOf σ x).getLast? = some a ∧ (evalWord σ w).head? = some b := by
    rw [Occurrence, eval_cons]
    generalize imageOf σ x = u at *
    induction u using List.reverseRecOn with
    | nil => simp at hp
    | append_singleton u c _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hp
      subst p
      rw [List.append_assoc, List.drop_left]
      rw [List.getLast?_concat, List.cons_append, List.nil_append, List.cons_prefix_cons]
      cases evalWord σ w <;> simp [List.cons_prefix_cons]
      grind
  constructor
  · rintro ⟨ht, he, _⟩
    refine ⟨(ho.mp ht).1, (ho.mp ht).2, ?_⟩
    rintro ⟨rfl, h⟩
    obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp h
    apply he
    change 1 = p + 1 at hp
    exact ⟨ht, 0, List.prefix_append _ r, by simp [evalWord]; omega⟩
  · rintro ⟨h₁, h₂, hn⟩
    refine ⟨ho.mpr ⟨h₁, h₂⟩, ?_, ?_⟩
    · rintro ⟨_, _ | i, he, hi⟩
      · apply hn
        cases w with
        | nil => simp [List.cons_prefix_cons] at he
        | cons c w => simpa [List.cons_prefix_cons, eq_comm] using he
      · rw [List.take_succ_cons, eval_cons, List.length_append] at hi
        omega
    · rintro ⟨_, _ | i, v, k, hi, hv, hk⟩
      · simp at hi
        subst x
        have hl := hv.length_le
        simp [imageOf] at hp
        simp [evalWord] at hk
        simp at hl
        omega
      · rw [List.take_succ_cons, eval_cons, List.length_append] at hk
        omega

private theorem crossing_cons (σ : V → List α) (x : α ⊕ V) (w : List (α ⊕ V)) (a b : α) :
    (∃ p, Crossing σ (x :: w) [a, b] p) ↔ (∃ p, Crossing σ w [a, b] p) ∨
      (imageOf σ x).getLast? = some a ∧ (evalWord σ w).head? = some b ∧
        ¬ (x = Sum.inl a ∧ w.head? = some (Sum.inl b)) := by
  constructor
  · rintro ⟨p, h⟩
    by_cases hp : (imageOf σ x).length ≤ p
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
      exact .inl ⟨k, (shift_crossing ..).mp h⟩
    by_cases he : (imageOf σ x).length = p + 1
    · exact .inr ((boundary_crossing σ x w a b p he).mp h)
    exfalso
    cases x with
    | inl c => simp [imageOf] at hp he; omega
    | inr v =>
      apply h.2.2
      refine ⟨h.1, 0, v, p, rfl, ?_, by simp [evalWord]⟩
      have ht := h.1.2
      change [a, b] <+: (σ v ++ evalWord σ w).drop p at ht
      change ¬(σ v).length ≤ p at hp
      change (σ v).length ≠ p + 1 at he
      rw [List.drop_append_of_le_length (by omega), List.prefix_iff_eq_take,
        List.take_append_of_le_length (by simp; omega)] at ht
      exact List.prefix_iff_eq_take.mpr ht
  · rintro (⟨p, h⟩ | h)
    · exact ⟨_, (shift_crossing σ x w a b p).mpr h⟩
    · have hne : imageOf σ x ≠ [] := fun he => by simp [he] at h
      have hl := List.length_pos_iff.mpr hne
      exact ⟨_, (boundary_crossing σ x w a b ((imageOf σ x).length - 1) (by omega)).mpr h⟩

/-- A crossing at a variable boundary cannot disappear when more symbols are
prepended. -/
theorem no_crossing_suffix {σ : V → List α} {u w : List (α ⊕ V)} {a b : α}
    (h : ¬ ∃ p, Crossing σ (u ++ w) [a, b] p) : ¬ ∃ p, Crossing σ w [a, b] p := by
  induction u with
  | nil => exact h
  | cons x u ih => exact ih (fun e => h ((crossing_cons ..).mpr (.inl e)))

/-- A noncrossing pair cannot span either end of a variable following a literal prefix. -/
theorem separated_variable {σ : V → List α} {u : List α} {v : V} {w : List (α ⊕ V)}
    {a b : α} (h : ¬ ∃ p, Crossing σ (u.map Sum.inl ++ Sum.inr v :: w) [a, b] p) :
    (u.getLast? = some a → (σ v).head? ≠ some b) ∧
    ((σ v).getLast? = some a → (evalWord σ w).head? ≠ some b) := by
  constructor
  · intro hu hv
    obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp hu
    rw [List.map_append, List.append_assoc] at h
    apply no_crossing_suffix h
    apply (crossing_cons σ (.inl a) (.inr v :: w) a b).mpr
    right
    exact ⟨rfl, by rw [eval_cons]; exact head_of_append hv, by simp⟩
  · intro hv hw
    exact no_crossing_suffix h ((crossing_cons ..).mpr (.inr ⟨hv, hw, by simp⟩))

private def Shielded (σ : V → List α) (a b : α) (w : List (α ⊕ V)) : Prop :=
  ∀ l v r, w = l ++ Sum.inr v :: r →
    ((σ v).head? = some b → ∃ c, l.getLast? = some (Sum.inl c) ∧ c ≠ a) ∧
    ((σ v).getLast? = some a → ∃ c, r.head? = some (Sum.inl c) ∧ c ≠ b)

private theorem shielded_append (σ : V → List α) (a b : α) {l r : List (α ⊕ V)}
    (hl : Shielded σ a b l) (hr : Shielded σ a b r) : Shielded σ a b (l ++ r) := by
  intro u v w he
  rcases List.append_eq_append_iff.mp he with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
  · obtain ⟨h, h'⟩ := hr t v w ht
    refine ⟨fun hv => ?_, h'⟩
    obtain ⟨c, hc, hn⟩ := h hv
    exact ⟨c, by simp [List.getLast?_append, hc], hn⟩
  · cases t with
    | nil =>
      simp only [List.append_nil, List.nil_append] at *
      obtain ⟨h, h'⟩ := hr [] v w ht.symm
      refine ⟨fun hv => ?_, h'⟩
      obtain ⟨c, hc, _⟩ := h hv
      contradiction
    | cons x t =>
      rw [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      obtain ⟨h, h'⟩ := hl u v t rfl
      refine ⟨h, fun hv => ?_⟩
      obtain ⟨c, hc, hn⟩ := h' hv
      exact ⟨c, head_of_append hc, hn⟩

private theorem shielded_not_crossing {σ : V → List α} {a b : α} {w : List (α ⊕ V)}
    (hne : ∀ v, Sum.inr v ∈ w → σ v ≠ []) (l : List (α ⊕ V))
    (h : Shielded σ a b (l ++ w)) : ¬ ∃ p, Crossing σ w [a, b] p := by
  induction w generalizing l with
  | nil => rintro ⟨p, ho, _⟩; simp [Occurrence, evalWord] at ho
  | cons x w ih =>
    have tail := ih (fun v hv => hne v (List.mem_cons_of_mem _ hv)) (l ++ [x])
      (by simpa only [List.append_assoc, List.singleton_append])
    rw [crossing_cons]
    rintro (hc | ⟨hx, hw, hn⟩)
    · exact tail hc
    · cases x with
      | inr v =>
        obtain ⟨c, hc, hneq⟩ := (h l v w rfl).2 hx
        obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hc
        exact hneq (by simpa [evalWord] using hw)
      | inl c =>
        have hc : c = a := by simpa [imageOf] using hx
        subst c
        cases w with
        | nil => simp [evalWord] at hw
        | cons y r =>
          cases y with
          | inl d =>
            have hd : d = b := by simpa [evalWord] using hw
            exact hn ⟨rfl, by simp [hd]⟩
          | inr v =>
            have hv : (σ v).head? = some b := by
              rw [eval_cons] at hw
              have hv := hne v (by simp)
              cases h' : σ v with
              | nil => exact (hv h').elim
              | cons c t => simpa [imageOf, h'] using hw
            obtain ⟨d, hd, hne⟩ := (h (l ++ [.inl a]) v r (by simp)).1 hv
            exact hne (by simpa using hd.symm)

private theorem shielded_letters (σ : V → List α) (a b : α) (p : List α) :
    Shielded σ a b (p.map Sum.inl) := by
  intro l v r he
  have hv : Sum.inr v ∈ p.map (Sum.inl (β := V)) := he.symm ▸ List.mem_append_right l (by simp)
  simp at hv

private theorem shielded_expose (f : V → View α) (a b : α)
    (hg : ∀ v, Guard a b (f v)) (w : List (α ⊕ V)) :
    Shielded (fun v => (f v).2.1) a b (w.flatMap (exposeSymbol f)) := by
  induction w with
  | nil => intro l v r he; simp at he
  | cons x w ih =>
    rw [List.flatMap_cons]
    apply shielded_append _ _ _ _ ih
    cases x with
    | inl c => exact shielded_letters _ _ _ [c]
    | inr v =>
      simp only [exposeSymbol, Sum.elim_inr]
      split
      · rw [List.append_nil, ← List.map_append]
        exact shielded_letters _ _ _ _
      · intro l u r he
        rw [List.append_assoc, List.singleton_append] at he
        have hl : l = (f v).1.map Sum.inl ∧ u = v ∧ r = (f v).2.2.map Sum.inl := by
          rcases List.append_eq_append_iff.mp he with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
          · cases t with
            | nil =>
              simp only [List.append_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq] at e ht
              exact ⟨ht, e.1.symm, e.2.symm⟩
            | cons y t =>
              simp only [List.cons_append, List.cons.injEq] at e
              have hu : Sum.inr u ∈ (f v).2.2.map (Sum.inl (β := V)) := by rw [e.2]; simp
              simp at hu
          · cases t with
            | nil =>
              simp only [List.append_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq] at e ht
              exact ⟨ht.symm, e.1, e.2⟩
            | cons y t =>
              simp only [List.cons_append, List.cons.injEq] at e
              have hu : Sum.inr u ∈ (f v).1.map (Sum.inl (β := V)) := by rw [ht, ← e.1]; simp
              simp at hu
        obtain ⟨rfl, rfl, rfl⟩ := hl
        constructor
        · intro hu
          obtain ⟨c, hc, hn⟩ := (hg u).1 hu
          exact ⟨c, by simp [hc], hn⟩
        · intro hu
          obtain ⟨c, hc, hn⟩ := (hg u).2 hu
          exact ⟨c, by simp [hc], hn⟩

private theorem expose_not_crossing (s : State α V) (f : V → View (Letter α))
    (h : Valid (Expose s f)) (a b : Letter α) (hg : ∀ v, Guard a b (f v)) :
    ¬ CrossingFactor (Expose s f).equation (Expose s f).subst [a, b] := by
  rintro ⟨p, hc | hc⟩
  · exact shielded_not_crossing (σ := (Expose s f).subst)
      (w := (Expose s f).equation.lhs)
      (fun v hv => (h.1.2 v).mpr (List.mem_append_left _ hv)) []
      (shielded_expose f a b hg s.equation.lhs) ⟨p, hc⟩
  · exact shielded_not_crossing (σ := (Expose s f).subst)
      (w := (Expose s f).equation.rhs)
      (fun v hv => (h.1.2 v).mpr (List.mem_append_right _ hv)) []
      (shielded_expose f a b hg s.equation.rhs) ⟨p, hc⟩

/-- Starting from a valid state, cutting preserves validity and the evaluated left-hand
side and leaves no crossing blocks. -/
theorem cut_effect [DecidableEq α] (s : State α V) (hs : Valid s) :
    (Valid (Cut s) ∧ ∀ a, ¬ CrossingBlock (Cut s).equation (Cut s).subst a) ∧
    evalWord (Cut s).subst (Cut s).equation.lhs = evalWord s.subst s.equation.lhs := by
  obtain ⟨hv, he⟩ := expose_valid s (fun v => CutView (s.subst v)) hs
    (fun v => (cut_spec _).1)
  exact ⟨⟨hv, fun a => expose_not_crossing s _ hv a a (fun v => (cut_spec _).2 a)⟩, he⟩

/-- Starting from a valid state with disjoint letter sets `L` and `R`, popping preserves
validity and the evaluated left-hand side and leaves no crossing pair from `L` to `R`. -/
theorem pop_effect [DecidableEq α] (s : State α V) (L R : Finset (Letter α))
    (hs : Valid s) (hd : Disjoint L R) :
    (Valid (Pop L R s) ∧ ∀ a ∈ L, ∀ b ∈ R,
      ¬ CrossingPair (Pop L R s).equation (Pop L R s).subst a b) ∧
    evalWord (Pop L R s).subst (Pop L R s).equation.lhs =
      evalWord s.subst s.equation.lhs := by
  obtain ⟨hv, he⟩ := expose_valid s (fun v => PopView L R (s.subst v)) hs
    (fun v => (pop_spec L R _ hd).1)
  refine ⟨⟨hv, ?_⟩, he⟩
  rintro a ha b hb ⟨_, hc⟩
  exact expose_not_crossing s _ hv a b (fun v => (pop_spec L R _ hd).2 a ha b hb) hc

end Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted
