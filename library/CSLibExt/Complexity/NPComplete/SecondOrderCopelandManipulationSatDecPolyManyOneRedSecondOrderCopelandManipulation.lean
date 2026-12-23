/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SecondOrderCopelandManipulationDefs

import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Algorithms.Lean.Graph.Kosaraju
import MathlibExt.GameTheory.Matching.StableMechanism
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to second-order Copeland manipulation

The theorem `satDec_polyManyOneRed_secondOrderCopelandManipulation` uses Cook–Levin to
produce a dense formula on every input. It assigns eight candidates to each clause and
variable, with a further block for the distinguished candidate. Pairs of sincere ballots
fix all contests except one per variable. The manipulator's order resolves those contests
and can realize every assignment.

Each satisfied literal lowers its clause leader's second-order score by two. An unsatisfied
clause ties the distinguished candidate for first place. The proof constructs the encoded
ballots by polynomial-time scans and bounded iterations over framed lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation

open scoped BigOperators
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers)

private abbrev Block (m n : ℕ) := Fin (m + 1) ⊕ Fin n
private abbrev Alt (m n : ℕ) := Block m n × Fin 8

private def champion (m n : ℕ) : Alt m n := (.inl 0, 0)

/-- The two leading candidates have score 3, and the other six have score -1. -/
private def clauseEdges (s t : Fin 8) : Bool :=
  (![
    [1, 4, 5, 6, 7], [2, 3, 5, 6, 7], [0, 3, 4], [0, 4, 5],
    [1, 5, 6], [2, 6, 7], [2, 3, 7], [2, 3, 4]
  ] : Fin 8 → List (Fin 8)) s |>.contains t

/-- In a variable block the sole contest decided by the manipulator is between slots 0 and 4. -/
private def variableEdges (v : Bool) (s t : Fin 8) : Bool :=
  let d := (t.val + 8 - s.val) % 8
  decide (0 < d ∧ d < 4) ||
    (d == 4 && if s == 0 then v else if s == 4 then !v else decide (s < t))

private def parity (s : Fin 8) : Bool := decide (s.val % 2 = 0)

private def between (before : Bool) (s t : Fin 8) : Bool :=
  before == (parity s == parity t)

/-- The distinguished block and each clause block beat four candidates in each variable
block. A clause selecting a literal takes its losing endpoint if the literal is satisfied. -/
private def selected (literal : Option Bool) (t : Fin 8) : Bool :=
  match literal with
  | none => ([0, 4, 1, 5] : List (Fin 8)).contains t
  | some b => ([if b then 4 else 0, 1, 5, 6] : List (Fin 8)).contains t

private def across (literal : Option Bool) (s t : Fin 8) : Bool :=
  decide (s.val < 4) == selected literal t

private def beats {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (assign : Fin n → Bool) (a b : Alt m n) : Bool :=
  match a.1, b.1 with
  | .inl i, .inl j => if i = j then clauseEdges a.2 b.2 else between (decide (i < j)) a.2 b.2
  | .inr i, .inr j =>
    if i = j then variableEdges (assign i) a.2 b.2 else between (decide (i < j)) a.2 b.2
  | .inl i, .inr j => across (lits i j) a.2 b.2
  | .inr i, .inl j => !across (lits j i) b.2 a.2

private def clauseScore (s : Fin 8) : ℤ := if s.val < 2 then 3 else -1

private def variableScore (v : Bool) (s : Fin 8) : ℤ :=
  if s == 0 then (if v then 1 else -1) else if s == 4 then (if v then -1 else 1)
  else if s.val < 4 then 1 else -1

private def score {m n : ℕ} (assign : Fin n → Bool) (a : Alt m n) : ℤ :=
  match a.1 with
  | .inl _ => clauseScore a.2
  | .inr i => variableScore (assign i) a.2

private def payoff (out inward : Bool) : ℤ :=
  (if out then 1 else 0) - (if inward then 1 else 0)

private theorem clause_tournament : ∀ s t : Fin 8, s ≠ t →
    clauseEdges s t = !(clauseEdges t s) := by decide

private theorem variable_tournament : ∀ v s t, s ≠ t →
    variableEdges v s t = !(variableEdges v t s) := by decide

private theorem between_reverse : ∀ b s t, between b s t = !(between (!b) t s) := by decide

private theorem beats_irrefl {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (assign : Fin n → Bool) (a : Alt m n) : beats lits assign a a = false := by
  have hc : ∀ s, clauseEdges s s = false := by decide
  have hv : ∀ v s, variableEdges v s s = false := by decide
  rcases a with ⟨i, s⟩
  cases i <;> simp [beats, hc, hv]

private theorem beats_reverse {m n : ℕ} {lits : Fin (m + 1) → Fin n → Option Bool}
    {assign : Fin n → Bool} {a b : Alt m n} (h : a ≠ b) :
    beats lits assign a b = !(beats lits assign b a) := by
  have lt_flip {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
      decide (j < i) = !(decide (i < j)) := by
    rcases lt_or_gt_of_ne hij with hlt | hlt <;> simp [hlt, not_lt_of_gt hlt]
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i = j
      · subst j
        exact by simpa [beats] using clause_tournament s t (fun hst => h (by simp [hst]))
      · simpa [beats, hij, Ne.symm hij, lt_flip hij] using between_reverse (decide (i < j)) s t
    | inr j => simp [beats]
  | inr i =>
    cases j with
    | inl j => rfl
    | inr j =>
      by_cases hij : i = j
      · subst j
        exact by
          simpa [beats] using variable_tournament (assign i) s t (fun hst => h (by simp [hst]))
      · simpa [beats, hij, Ne.symm hij, lt_flip hij] using between_reverse (decide (i < j)) s t

private theorem sum_payoff_clause : ∀ s,
    (∑ t, payoff (clauseEdges s t) (clauseEdges t s)) = clauseScore s := by decide

private theorem sum_payoff_variable : ∀ v s,
    (∑ t, payoff (variableEdges v s t) (variableEdges v t s)) = variableScore v s := by decide

private theorem sum_payoff_between : ∀ b s,
    (∑ t, payoff (between b s t) (between (!b) t s)) = 0 := by decide

private theorem sum_payoff_across : ∀ l s,
    (∑ t, payoff (across l s t) (!across l s t)) = 0 := by decide

private theorem sum_payoff_across_rev : ∀ l s,
    (∑ t, payoff (!across l t s) (across l t s)) = 0 := by decide

private theorem sum_payoff {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (assign : Fin n → Bool) (a : Alt m n) :
    (∑ b, payoff (beats lits assign a b) (beats lits assign b a)) = score assign a := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  rcases a with ⟨i | i, s⟩
  · have h (j : Fin (m + 1)) :
        (∑ t, payoff (beats lits assign (.inl i, s) (.inl j, t))
          (beats lits assign (.inl j, t) (.inl i, s))) = if j = i then clauseScore s else 0 := by
      by_cases h : j = i
      · subst j
        simpa [beats] using sum_payoff_clause s
      · have hflip : decide (j < i) = !(decide (i < j)) := by
          rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, not_lt_of_gt hl]
        simpa [beats, h, Ne.symm h, hflip] using sum_payoff_between (decide (i < j)) s
    have hc (j : Fin n) :
        (∑ t, payoff (beats lits assign (.inl i, s) (.inr j, t))
          (beats lits assign (.inr j, t) (.inl i, s))) = 0 :=
      sum_payoff_across (lits i j) s
    simp [h, hc, score]
  · have h (j : Fin n) :
        (∑ t, payoff (beats lits assign (.inr i, s) (.inr j, t))
          (beats lits assign (.inr j, t) (.inr i, s))) =
            if j = i then variableScore (assign i) s else 0 := by
      by_cases h : j = i
      · subst j
        simpa [beats] using sum_payoff_variable (assign i) s
      · have hflip : decide (j < i) = !(decide (i < j)) := by
          rcases lt_or_gt_of_ne h with hl | hl <;> simp [hl, not_lt_of_gt hl]
        simpa [beats, h, Ne.symm h, hflip] using sum_payoff_between (decide (i < j)) s
    have hc (j : Fin (m + 1)) :
        (∑ t, payoff (beats lits assign (.inr i, s) (.inl j, t))
          (beats lits assign (.inl j, t) (.inr i, s))) = 0 :=
      sum_payoff_across_rev (lits j i) s
    simp [h, hc, score]

private def secondary {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (assign : Fin n → Bool) (a : Alt m n) : ℤ :=
  ∑ b, if beats lits assign a b then score assign b else 0

private def clauseLocal (s : Fin 8) : ℤ :=
  ∑ t, if clauseEdges s t then clauseScore t else 0

private theorem clauseLocal_zero : clauseLocal 0 = -1 := by decide
private theorem clauseLocal_one : clauseLocal 1 = -5 := by decide

private theorem clause_between_zero : ∀ b s,
    (∑ t, if between b s t then clauseScore t else 0) = 0 := by decide

private theorem literal_contribution : ∀ (l : Option Bool) (v : Bool) (s : Fin 8), s.val < 2 →
    (∑ t, if across l s t then variableScore v t else 0) = if l = some v then -2 else 0 := by
  decide

private theorem secondary_clause {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (assign : Fin n → Bool) (i : Fin (m + 1)) (s : Fin 8) (hs : s.val < 2) :
    secondary lits assign (.inl i, s) =
      clauseLocal s + ∑ j, if lits i j = some (assign j) then -2 else 0 := by
  classical
  unfold secondary
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have h (j : Fin (m + 1)) :
      (∑ t, if beats lits assign (.inl i, s) (.inl j, t) then
        score assign (.inl j, t) else 0) = if j = i then clauseLocal s else 0 := by
    by_cases hj : j = i
    · subst j
      simp [beats, score, clauseLocal]
    · simpa [beats, score, hj, Ne.symm hj] using clause_between_zero (decide (i < j)) s
  have hc (j : Fin n) :
      (∑ t, if beats lits assign (.inl i, s) (.inr j, t) then
        score (m := m) assign (.inr j, t) else 0) =
          if lits i j = some (assign j) then -2 else 0 :=
    literal_contribution (lits i j) (assign j) s hs
  simp [h, hc]

private theorem variableScore_lt (v s) : variableScore v s < 3 := by
  revert v s
  decide

private theorem secondary_winner {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (assign : Fin n → Bool) (hp : ∀ j, lits 0 j = none) :
    (∀ a, a ≠ champion m n → score assign a < score assign (champion m n) ∨
      (score assign a = score assign (champion m n) ∧
        secondary lits assign a < secondary lits assign (champion m n))) ↔
      ∀ i : Fin m, ∃ j, lits i.succ j = some (assign j) := by
  classical
  have hfirst : score assign (champion m n) = 3 := rfl
  have hsecond : secondary lits assign (champion m n) = -1 := by
    simp [champion, secondary_clause _ _ _ _ (by decide : (0 : Fin 8).val < 2),
      hp, clauseLocal_zero]
  rw [hfirst, hsecond]
  constructor
  · intro h i
    have hi := h (.inl i.succ, 0) (by simp [champion, Fin.succ_ne_zero])
    change (3 : ℤ) < 3 ∨ _ at hi
    have ht := (hi.resolve_left (lt_irrefl 3)).2
    rw [secondary_clause _ _ _ _ (by decide : (0 : Fin 8).val < 2), clauseLocal_zero] at ht
    by_contra hn
    simp only [not_exists] at hn
    simp [hn] at ht
  · intro h a ha
    rcases a with ⟨i | i, s⟩
    · by_cases hs : s.val < 2
      · right
        refine ⟨ite_eq_left hs, ?_⟩
        rw [secondary_clause _ _ _ _ hs]
        have hle (j : Fin n) : (if lits i j = some (assign j) then (-2 : ℤ) else 0) ≤ 0 := by
          split <;> omega
        have hsum := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => hle j)
        have hs' : s = 0 ∨ s = 1 := by
          have := s.isLt
          omega
        rcases hs' with rfl | rfl
        · rw [clauseLocal_zero]
          have hi : i ≠ 0 := fun he => ha (by simp [champion, he])
          obtain ⟨j, hj⟩ := h (i.pred hi)
          simp only [Fin.succ_pred] at hj
          have hjle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
            (fun k _ => show (if lits i k = some (assign k) then (-2 : ℤ) else 0) ≤
                (if k = j then -2 else 0) by
              by_cases hk : k = j
              · subst k
                simp [hj]
              · simp [hk, hle k])
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hjle
          omega
        · rw [clauseLocal_one]
          omega
      · left
        change clauseScore s < 3
        simp [clauseScore, hs]
    · exact Or.inl (variableScore_lt (assign i) s)

/-! ## From the tournament to ballots -/

private def switch {m n : ℕ} (a b : Alt m n) : Bool :=
  match a.1, b.1 with
  | .inr i, .inr j =>
    (i == j) && (((a.2 == 0) && (b.2 == 4)) || ((a.2 == 4) && (b.2 == 0)))
  | _, _ => false

private theorem switch_iff {m n : ℕ} {a b : Alt m n} :
    switch a b = true ↔ ∃ i : Fin n,
      (a = (.inr i, 0) ∧ b = (.inr i, 4)) ∨ (a = (.inr i, 4) ∧ b = (.inr i, 0)) := by
  rcases a with ⟨i | i, s⟩ <;> rcases b with ⟨j | j, t⟩
  · simp [switch]
  · simp [switch]
  · simp [switch]
  · simp only [switch, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq,
      Sum.inr.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨i, h.imp (fun ⟨h₁, h₂⟩ => ⟨⟨rfl, h₁⟩, rfl, h₂⟩)
        (fun ⟨h₁, h₂⟩ => ⟨⟨rfl, h₁⟩, rfl, h₂⟩)⟩
    · rintro ⟨k, h | h⟩ <;> obtain ⟨⟨rfl, h₁⟩, rfl, h₂⟩ := h
      · exact ⟨rfl, Or.inl ⟨h₁, h₂⟩⟩
      · exact ⟨rfl, Or.inr ⟨h₁, h₂⟩⟩

private theorem switch_symm {m n : ℕ} (a b : Alt m n) : switch a b = switch b a := by
  rw [Bool.eq_iff_iff, switch_iff, switch_iff]
  aesop

private theorem beats_of_no_switch {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (v w : Fin n → Bool) (a b : Alt m n) (h : switch a b = false) :
    beats lits v a b = beats lits w a b := by
  have hlocal : ∀ v w s t, ¬ ((s = 0 ∧ t = 4) ∨ (s = 4 ∧ t = 0)) →
      variableEdges v s t = variableEdges w s t := by decide
  rcases a with ⟨i | i, s⟩ <;> rcases b with ⟨j | j, t⟩
  all_goals try rfl
  by_cases he : i = j
  · subst j
    simp only [beats, ↓reduceIte]
    apply hlocal
    intro hs
    have H := (switch_iff (a := ((.inr i, s) : Alt m n)) (b := (.inr i, t))).2
      ⟨i, hs.imp (fun ⟨hs, ht⟩ => by simp [hs, ht]) (fun ⟨hs, ht⟩ => by simp [hs, ht])⟩
    simp [h] at H
  · simp [beats, he]

private def fixed {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (a b : Alt m n) : Bool :=
  !switch a b && beats lits (fun _ => false) a b

private theorem fixed_ne {m n : ℕ} {lits : Fin (m + 1) → Fin n → Option Bool}
    {a b : Alt m n} (h : fixed lits a b = true) : a ≠ b := by
  rintro rfl
  simp [fixed, beats_irrefl] at h

private def allAlts (m n : ℕ) : List (Alt m n) :=
  (List.ofFn fun i : Fin (m + 1) => List.ofFn fun s => (Sum.inl i, s)).flatten ++
    (List.ofFn fun i : Fin n => List.ofFn fun s => (Sum.inr i, s)).flatten

private theorem mem_allAlts {m n : ℕ} (a : Alt m n) : a ∈ allAlts m n := by
  rcases a with ⟨i | i, s⟩
  · exact List.mem_append_left _ (List.mem_flatten.2
      ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_ofFn.2 ⟨s, rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_flatten.2
      ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_ofFn.2 ⟨s, rfl⟩⟩)

private theorem sum_allAlts {m n : ℕ} (f : Alt m n → ℤ) :
    ((allAlts m n).map f).sum = ∑ a, f a := by
  simp only [allAlts, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, Fintype.sum_prod_type, Fintype.sum_sum_type]

private def name {m n : ℕ} (a : Alt m n) : ℕ :=
  match a.1 with
  | .inl i => 16 * i.val + a.2.val
  | .inr j => 16 * j.val + 8 + a.2.val

private theorem name_injective {m n : ℕ} : Function.Injective (@name m n) := by
  rintro ⟨i | i, s⟩ ⟨j | j, t⟩ h
  all_goals have hs := s.isLt; have ht := t.isLt; simp only [name] at h
  all_goals first
    | have hi : i.val = j.val := by omega
      have hst : s.val = t.val := by omega
      rw [Fin.ext hi, Fin.ext hst]
    | omega

private def rest {m n : ℕ} (x y : Alt m n) : List (Alt m n) :=
  (allAlts m n).filter fun a => a != x && a != y

private def pairBallots {m n : ℕ} (x y : Alt m n) : List (List (Alt m n)) :=
  [x :: y :: rest x y, (y :: x :: rest x y).reverse]

private def ballotsFrom {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool) (x : Alt m n) :
    List (List (Alt m n)) :=
  (allAlts m n).flatMap fun y => if fixed lits x y then pairBallots x y else []

private def ballots {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool) :
    List (List (Alt m n)) :=
  (allAlts m n).flatMap (ballotsFrom lits)

private def election {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool) :
    SecondOrderCopelandManipulationInstance :=
  ((allAlts m n).map name, (ballots lits).map (List.map name), 0)

private theorem allAlts_nodup (m n : ℕ) : (allAlts m n).Nodup := by
  apply List.Nodup.append
  · apply List.nodup_flatten.2
    constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      exact List.nodup_ofFn.2 (fun _ _ h => congrArg Prod.snd h)
    · rw [List.pairwise_ofFn]
      intro i j hij
      rw [List.disjoint_left]
      intro a hai haj
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hai
      obtain ⟨t, ht⟩ := List.mem_ofFn.1 haj
      exact (ne_of_lt hij) (Sum.inl.inj (congrArg Prod.fst ht.symm))
  · apply List.nodup_flatten.2
    constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      exact List.nodup_ofFn.2 (fun _ _ h => congrArg Prod.snd h)
    · rw [List.pairwise_ofFn]
      intro i j hij
      rw [List.disjoint_left]
      intro a hai haj
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hai
      obtain ⟨t, ht⟩ := List.mem_ofFn.1 haj
      exact (ne_of_lt hij) (Sum.inr.inj (congrArg Prod.fst ht.symm))
  · intro a ha hb
    obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 ha
    obtain ⟨k, hk, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hk
    obtain ⟨s, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨t, ht⟩ := List.mem_ofFn.1 hb
    cases ht

private theorem mem_front {m n : ℕ} (x y a : Alt m n) : a ∈ x :: y :: rest x y := by
  by_cases hx : a = x
  · simp [hx]
  by_cases hy : a = y
  · simp [hy]
  simp [rest, hx, hy, mem_allAlts]

private theorem front_perm {m n : ℕ} {x y : Alt m n} (h : x ≠ y) :
    (x :: y :: rest x y).Perm (allAlts m n) := by
  have hn : (x :: y :: rest x y).Nodup := by
    simp [rest, List.nodup_cons, h, (allAlts_nodup m n).filter]
  exact (List.perm_ext_iff_of_nodup hn (allAlts_nodup m n)).2
    (fun a => iff_of_true (mem_front x y a) (mem_allAlts a))

private theorem ballots_perm {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    {l : List (Alt m n)} (hl : l ∈ ballots lits) : l.Perm (allAlts m n) := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hl
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 hx
  split at hy
  next h =>
    have hn := fixed_ne h
    simp only [pairBallots, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact front_perm hn
    · have hr : rest y x = rest x y := by simp [rest, Bool.and_comm]
      rw [← hr]
      exact (List.reverse_perm _).trans (front_perm hn.symm)
  next => exact (List.not_mem_nil hy).elim

private theorem election_wellFormed {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool) :
    WellFormed (election lits) := by
  refine ⟨(allAlts_nodup m n).map name_injective, ?_, ?_⟩
  · intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    exact (ballots_perm lits hl).map name
  · exact List.mem_map.2 ⟨champion m n, mem_allAlts _, rfl⟩

private def ballotMargin {α : Type} [BEq α] (a b : α) (l : List α) : ℤ :=
  payoff (decide (l.idxOf a < l.idxOf b)) (decide (l.idxOf b < l.idxOf a))

private theorem idxOf_name {m n : ℕ} (l : List (Alt m n)) (a : Alt m n) :
    (l.map name).idxOf (name a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a = b
    · subst b; simp
    · have he : name a ≠ name b := fun he => h (name_injective he)
      simp [List.idxOf_cons_ne, Ne.symm h, Ne.symm he, ih]

open Cslib.Algorithms.Lean.StronglyConnectedComponents.KosarajuInternal (idxOf_reverse_add)

private theorem reverse_margin {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a b : α)
    (hn : l.Nodup) (ha : a ∈ l) (hb : b ∈ l) :
    ballotMargin a b l.reverse = -ballotMargin a b l := by
  have h₁ := idxOf_reverse_add hn ha
  have h₂ := idxOf_reverse_add hn hb
  have e₁ : l.reverse.idxOf a < l.reverse.idxOf b ↔ l.idxOf b < l.idxOf a := by omega
  have e₂ : l.reverse.idxOf b < l.reverse.idxOf a ↔ l.idxOf a < l.idxOf b := by omega
  simp only [ballotMargin, e₁, e₂, payoff]
  split <;> split <;> omega

private theorem pair_margin {m n : ℕ} {x y : Alt m n} (hxy : x ≠ y) (a b : Alt m n) :
    ((pairBallots x y).map (ballotMargin a b)).sum =
      if x = a ∧ y = b then 2 else if x = b ∧ y = a then -2 else 0 := by
  have hr : rest y x = rest x y := by simp [rest, Bool.and_comm]
  have hn : (y :: x :: rest x y).Nodup := by
    rw [← hr]
    exact (front_perm hxy.symm).nodup_iff.2 (allAlts_nodup m n)
  have hm (z : Alt m n) : z ∈ y :: x :: rest x y := by rw [← hr]; exact mem_front y x z
  simp only [pairBallots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    reverse_margin _ _ _ hn (hm a) (hm b)]
  by_cases hab : a = b
  · subst b
    simp [ballotMargin, payoff, show ¬ (x = a ∧ y = a) from
      fun ⟨h, k⟩ => hxy (h.trans k.symm)]
  · simp only [ballotMargin, payoff, decide_eq_true_eq, List.idxOf_cons, beq_iff_eq]
    by_cases hxa : x = a <;> by_cases hya : y = a <;>
      by_cases hxb : x = b <;> by_cases hyb : y = b
    all_goals first
      | exact (hxy (hxa.trans hya.symm)).elim
      | exact (hxy (hxb.trans hyb.symm)).elim
      | exact (hab (hxa.symm.trans hxb)).elim
      | exact (hab (hya.symm.trans hyb)).elim
      | simp [hxa, hya, hxb, hyb, hab, Ne.symm hab]

private theorem ballot_sum {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (a b : Alt m n) (hab : a ≠ b) :
    ((ballots lits).map (ballotMargin a b)).sum =
      (if fixed lits a b then 2 else 0) - (if fixed lits b a then 2 else 0) := by
  classical
  have h (x y : Alt m n) :
      ((if fixed lits x y then pairBallots x y else []).map (ballotMargin a b)).sum =
      (if x = a ∧ y = b then (if fixed lits a b then 2 else 0) else 0) -
      (if x = b ∧ y = a then (if fixed lits b a then 2 else 0) else 0) := by
    by_cases he : fixed lits x y = true
    · rw [ite_eq_left he, pair_margin (fixed_ne he)]
      by_cases h₁ : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h₁
        simp [hab, he]
      · by_cases h₂ : x = b ∧ y = a
        · obtain ⟨rfl, rfl⟩ := h₂
          simp [Ne.symm hab, he]
        · simp [h₁, h₂]
    · by_cases h₁ : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h₁
        simp [hab, he]
      · by_cases h₂ : x = b ∧ y = a
        · obtain ⟨rfl, rfl⟩ := h₂
          simp [Ne.symm hab, he]
        · simp [he, h₁, h₂]
  simp only [ballots, ballotsFrom, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def, sum_allAlts, h, Finset.sum_sub_distrib]
  simp only [ite_and]
  simp

private noncomputable def candidateEquiv {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool) :
    Alt m n ≃ Candidate (election lits) :=
  Equiv.ofBijective (fun a => ⟨name a, List.mem_map.2 ⟨a, mem_allAlts a, rfl⟩⟩)
    ⟨fun _ _ h => name_injective (congrArg Subtype.val h), fun a => by
      obtain ⟨b, -, hb⟩ := List.mem_map.1 a.property
      exact ⟨b, Subtype.ext hb⟩⟩

private theorem name_candidateEquiv {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (a : Alt m n) : (candidateEquiv lits a).val = name a := rfl

open MathlibExt.GameTheory.SocialChoice (netPreference majorityPrefers_iff_netPreference_pos)

open Classical in
private theorem netPreference_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (P : Profile α β) (a b : α) :
    netPreference P a b = ∑ i, payoff (decide ((P i).lt a b)) (decide ((P i).lt b a)) := by
  classical
  simp only [netPreference, payoff, decide_eq_true_eq, Finset.sum_sub_distrib, Finset.sum_boole]

private abbrev Voters {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool) :=
  Fin ((election lits).2.1.length + 1)

private def Sincere {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (P : Profile (Candidate (election lits)) (Voters lits)) : Prop :=
  ∀ k : Fin (election lits).2.1.length, ∀ a b : Candidate (election lits),
    (P k.castSucc).lt a b ↔
      ((election lits).2.1.get k).idxOf a.val < ((election lits).2.1.get k).idxOf b.val

private noncomputable def assignment {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (P : Profile (Candidate (election lits)) (Voters lits)) (j : Fin n) : Bool :=
  open Classical in
  decide ((P (Fin.last _)).lt (candidateEquiv lits (.inr j, 0)) (candidateEquiv lits (.inr j, 4)))

private theorem majority_election {m n : ℕ} {lits : Fin (m + 1) → Fin n → Option Bool}
    {P : Profile (Candidate (election lits)) (Voters lits)} (hP : Sincere lits P) (a b : Alt m n) :
    MajorityPrefers P (candidateEquiv lits a) (candidateEquiv lits b) ↔
      beats lits (assignment lits P) a b = true := by
  classical
  rw [majorityPrefers_iff_netPreference_pos, netPreference_sum, Fin.sum_univ_castSucc]
  by_cases hab : a = b
  · subst b
    simp [beats_irrefl, payoff, fun k => (P k).irrefl (candidateEquiv lits a)]
  have hsum :
      (∑ k : Fin (election lits).2.1.length,
        payoff (decide ((P k.castSucc).lt (candidateEquiv lits a) (candidateEquiv lits b)))
          (decide ((P k.castSucc).lt (candidateEquiv lits b) (candidateEquiv lits a)))) =
        (if fixed lits a b then 2 else 0) - (if fixed lits b a then 2 else 0) := by
    rw [← ballot_sum lits a b hab]
    have hf (k : Fin (election lits).2.1.length) :
        payoff (decide ((P k.castSucc).lt (candidateEquiv lits a) (candidateEquiv lits b)))
          (decide ((P k.castSucc).lt (candidateEquiv lits b) (candidateEquiv lits a))) =
          ballotMargin (name a) (name b) ((election lits).2.1.get k) := by
      simp only [payoff, ballotMargin, decide_eq_true_eq, hP k, name_candidateEquiv]
    simp only [hf]
    rw [← List.sum_ofFn, ← Function.comp_def (f := ballotMargin (name a) (name b))
      (g := (election lits).2.1.get), ← List.map_ofFn, List.ofFn_get]
    unfold election
    have hname : ballotMargin (name a) (name b) ∘ List.map name = ballotMargin a b := by
      funext l
      simp only [Function.comp_apply, ballotMargin, idxOf_name]
    rw [List.map_map, hname]
  rw [hsum]
  let z := payoff
    (decide ((P (Fin.last _)).lt (candidateEquiv lits a) (candidateEquiv lits b)))
    (decide ((P (Fin.last _)).lt (candidateEquiv lits b) (candidateEquiv lits a)))
  have hsize : -1 ≤ z ∧ z ≤ 1 := by
    unfold z
    unfold payoff
    split <;> split <;> omega
  cases hs : switch a b
  · have hs' : switch b a = false := (switch_symm b a).trans hs
    simp only [fixed, hs, hs', Bool.not_false, Bool.true_and]
    rw [← beats_of_no_switch lits (assignment lits P) (fun _ => false) a b hs,
      ← beats_of_no_switch lits (assignment lits P) (fun _ => false) b a hs', beats_reverse hab]
    change 0 < _ - _ + z ↔ _
    cases beats lits (assignment lits P) b a <;> simp <;> omega
  · have hs' : switch b a = true := (switch_symm b a).trans hs
    simp only [fixed, hs, hs', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      sub_self, zero_add]
    have asymm {x y : Candidate (election lits)} (h : (P (Fin.last _)).lt x y) :
        ¬ (P (Fin.last _)).lt y x := fun k =>
      (P (Fin.last _)).irrefl x ((P (Fin.last _)).trans h k)
    obtain ⟨j, h | h⟩ := switch_iff.1 hs
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals
      have h₀ : ((.inr j, 0) : Alt m n) ≠ (.inr j, 4) :=
        fun e => (by decide : (0 : Fin 8) ≠ 4) (congrArg Prod.snd e)
      have h₀₄ : ∀ v, variableEdges v 0 4 = v := by decide
      have h₄₀ : ∀ v, variableEdges v 4 0 = !v := by decide
      have hn := (candidateEquiv lits).injective.ne h₀
      rcases (P (Fin.last _)).total hn with h₁ | h₁
      all_goals simp [beats, h₀₄, h₄₀, assignment, payoff, h₁, asymm h₁]

private theorem election_scores {m n : ℕ} {lits : Fin (m + 1) → Fin n → Option Bool}
    {P : Profile (Candidate (election lits)) (Voters lits)} (hP : Sincere lits P) (a : Alt m n) :
    copelandScore P (candidateEquiv lits a) = score (assignment lits P) a := by
  classical
  rw [copelandScore_eq, MathlibExt.GameTheory.SocialChoice.copelandScore,
    ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib,
    ← (candidateEquiv lits).sum_comp]
  simpa only [payoff, majority_election hP, decide_eq_true_eq] using
    sum_payoff lits (assignment lits P) a

private theorem election_secondary {m n : ℕ} {lits : Fin (m + 1) → Fin n → Option Bool}
    {P : Profile (Candidate (election lits)) (Voters lits)} (hP : Sincere lits P) (a : Alt m n) :
    secondOrderScore P (candidateEquiv lits a) = secondary lits (assignment lits P) a := by
  classical
  rw [secondOrderScore_eq, MathlibExt.GameTheory.SocialChoice.secondOrderCopelandScore,
    Finset.sum_filter, ← (candidateEquiv lits).sum_comp]
  simp only [secondary, majority_election hP, ← copelandScore_eq, election_scores hP]

private theorem election_winner {m n : ℕ} {lits : Fin (m + 1) → Fin n → Option Bool}
    {P : Profile (Candidate (election lits)) (Voters lits)} (hP : Sincere lits P)
    (hp : ∀ j, lits 0 j = none) :
    IsUniqueWinner P (candidateEquiv lits (champion m n)) ↔
      ∀ i : Fin m, ∃ j, lits i.succ j = some (assignment lits P j) := by
  unfold IsUniqueWinner
  rw [← (candidateEquiv lits).forall_congr_right]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, election_scores hP, election_secondary hP]
  exact secondary_winner lits _ hp

private def swapEndpoints {m n : ℕ} (v : Fin n → Bool) (a : Alt m n) : Alt m n :=
  match a.1 with
  | .inl _ => a
  | .inr j => if v j then a else (.inr j, Equiv.swap (0 : Fin 8) 4 a.2)

private theorem swapEndpoints_involutive {m n : ℕ} (v : Fin n → Bool) :
    Function.Involutive (@swapEndpoints m n v) := by
  rintro ⟨i | j, s⟩
  · rfl
  · cases h : v j <;> simp [swapEndpoints, h, Equiv.swap_apply_self]

private noncomputable def manipulator {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (v : Fin n → Bool) : MathlibExt.Order.StrictTotalOrder (Candidate (election lits)) :=
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder
    (fun a => name (swapEndpoints v ((candidateEquiv lits).symm a)))
    (name_injective.comp ((swapEndpoints_involutive v).injective.comp
      (candidateEquiv lits).symm.injective))

private noncomputable def sincereBallot {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (k : Fin (election lits).2.1.length) :
    MathlibExt.Order.StrictTotalOrder (Candidate (election lits)) :=
  let l := (election lits).2.1.get k
  have hl := (election_wellFormed lits).2.1 l (List.get_mem _ _)
  MathlibExt.GameTheory.Matching.StableMechanism.rankOrder (fun a => l.idxOf a.val)
    (fun a _ h => Subtype.ext ((List.idxOf_inj (hl.mem_iff.2 a.property)).1 h))

private noncomputable def profile {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (v : Fin n → Bool) : Profile (Candidate (election lits)) (Voters lits) :=
  Fin.lastCases (manipulator lits v) (sincereBallot lits)

private theorem profile_sincere {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (v : Fin n → Bool) : Sincere lits (profile lits v) := by
  intro k a b
  rw [profile, Fin.lastCases_castSucc]
  rfl

private theorem profile_assignment {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (v : Fin n → Bool) (j : Fin n) : assignment lits (profile lits v) j = v j := by
  classical
  unfold assignment
  rw [profile, Fin.lastCases_last, Bool.eq_iff_iff, decide_eq_true_eq]
  change name (swapEndpoints v ((candidateEquiv lits).symm
    (candidateEquiv lits (.inr j, 0)))) < name (swapEndpoints v ((candidateEquiv lits).symm
    (candidateEquiv lits (.inr j, 4)))) ↔ v j = true
  simp only [Equiv.symm_apply_apply]
  cases h : v j <;> simp [swapEndpoints, h, name]

private theorem election_feasible {m n : ℕ} (lits : Fin (m + 1) → Fin n → Option Bool)
    (hp : ∀ j, lits 0 j = none) :
    SecondOrderCopelandManipulationFeasible (election lits) ↔
      ∃ v : Fin n → Bool, ∀ i : Fin m, ∃ j, lits i.succ j = some (v j) := by
  constructor
  · rintro ⟨hmem, P, hP, hw⟩
    exact ⟨assignment lits P, (election_winner hP hp).1 hw⟩
  · rintro ⟨v, hv⟩
    refine ⟨(election_wellFormed lits).2.2, profile lits v, profile_sincere lits v,
      (election_winner (profile_sincere lits v) hp).2 ?_⟩
    simpa only [profile_assignment] using hv

/-! ## Polynomial-time ballot output -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polySize polyLengthLe polyConst)
open Computability (encodeNat decodeNat decode_encodeNat)
open Polynomial (X C)

private def packet (x y : Bits) : Bits := delimit x ++ y

private def frames {α : Type} (code : α → Bits) (xs : List α) : Bits :=
  (xs.map (delimit ∘ code)).flatten

@[simp] private theorem frames_cons {α : Type} (code : α → Bits) (x : α) (xs : List α) :
    frames code (x :: xs) = packet (code x) (frames code xs) := rfl

/-- A polynomial-time implementation specified on the inputs the reduction supplies. -/
private def Writes {α : Type} (input output : α → Bits) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x, f (input x) = output x

private def Reads {α : Type} (input : α → Bits) (output : α → Bool) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ x, f (input x) = output x

private theorem Writes.input {α : Type} (src : α → Bits) : Writes src src :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ => rfl⟩

private theorem Writes.const {α : Type} (src : α → Bits) (b : Bits) : Writes src (fun _ => b) :=
  ⟨_, polyConst _, fun _ => rfl⟩

private theorem Writes.apply {α : Type} {src a : α → Bits}
    {f : Bits → Bits} (h : Writes src a) (hf : IsPolyTime f) :
    Writes src (fun x => f (a x)) :=
  let ⟨g, hg, he⟩ := h
  ⟨f ∘ g, hg.comp hf, fun x => congrArg f (he x)⟩

private theorem Writes.append {α : Type} {src a b : α → Bits}
    (ha : Writes src a) (hb : Writes src b) :
    Writes src (fun x => a x ++ b x) :=
  let ⟨f, hf, he⟩ := ha
  let ⟨g, hg, ge⟩ := hb
  ⟨_, polyAppend hf hg, fun x => by rw [he, ge]⟩

private theorem Writes.frame {α : Type} {src a : α → Bits}
    (h : Writes src a) : Writes src (fun x => delimit (a x)) :=
  h.apply polyDelimit

private theorem Writes.pair {α : Type} {src a b : α → Bits}
    (ha : Writes src a) (hb : Writes src b) :
    Writes src (fun x => packet (a x) (b x)) :=
  ha.frame.append hb

private theorem Writes.left {α : Type} {src a b : α → Bits}
    (h : Writes src (fun x => packet (a x) (b x))) :
    Writes src a := by
  simpa only [packet, firstFrame_delimit] using h.apply polyFirstFrame

private theorem Writes.right {α : Type} {src a b : α → Bits}
    (h : Writes src (fun x => packet (a x) (b x))) :
    Writes src b := by
  simpa only [packet, afterFrame_delimit] using h.apply polyAfterFrame

private theorem Writes.branch {α : Type} {src a b : α → Bits} {q : α → Bool}
    (h : Reads src q) (ha : Writes src a) (hb : Writes src b) :
    Writes src (fun x => if q x then a x else b x) :=
  let ⟨f, hf, fe⟩ := h
  let ⟨g, hg, ge⟩ := ha
  let ⟨k, hk, ke⟩ := hb
  ⟨_, polyIte hf hg hk, fun x => by rw [fe, ge, ke]⟩

private theorem Reads.branch {α : Type} {src : α → Bits} {q : α → Bool}
    (h : Reads src q) {r₁ r₂ : α → Bool}
    (h₁ : Reads src r₁) (h₂ : Reads src r₂) :
    Reads src (fun x => if q x then r₁ x else r₂ x) :=
  let ⟨f, hf, fe⟩ := h
  let ⟨g, hg, ge⟩ := h₁
  let ⟨k, hk, ke⟩ := h₂
  ⟨_, polyIteB hf hg hk, fun x => by rw [fe, ge, ke]⟩

private theorem Reads.combine {α : Type} {src : α → Bits} {q r : α → Bool}
    (op : Bool → Bool → Bool) (hq : Reads src q) (hr : Reads src r) :
    Reads src (fun x => op (q x) (r x)) :=
  let ⟨f, hf, he⟩ := hq
  let ⟨g, hg, ge⟩ := hr
  ⟨_, IsPolyTime.combine op hf hg, fun x => by rw [he, ge]⟩

private theorem Reads.not {α : Type} {src : α → Bits} {q : α → Bool}
    (hq : Reads src q) : Reads src (fun x => !q x) :=
  let ⟨_, hf, he⟩ := hq
  ⟨_, polyNotB hf, fun x => congrArg Bool.not (he x)⟩

private theorem Writes.read {α : Type} {src a : α → Bits}
    {f : Bits → Bool} (h : Writes src a) (hf : IsPolyTime f) :
    Reads src (fun x => f (a x)) :=
  let ⟨g, hg, ge⟩ := h
  ⟨f ∘ g, hg.comp hf, fun x => congrArg f (ge x)⟩

private theorem Writes.index {α : Type} {src a b : α → Bits}
    (hi : Writes src a) (hs : Writes src b) :
    Writes src (fun x => frameAt (a x) (b x)) :=
  let ⟨f, hf, fe⟩ := hi
  let ⟨g, hg, ge⟩ := hs
  ⟨_, polyFrameAt hf hg, fun x => by rw [fe, ge]⟩

private theorem Writes.natLt {α : Type} {src a b : α → Bits}
    (ha : Writes src a) (hb : Writes src b) :
    Reads src (fun x => decide (decodeNat (a x) < decodeNat (b x))) :=
  let ⟨f, hf, fe⟩ := ha
  let ⟨g, hg, ge⟩ := hb
  ⟨_, polyNatLt hf hg, fun x => by rw [fe, ge]⟩

private theorem Writes.natEq {α : Type} {src a b : α → Bits}
    (ha : Writes src a) (hb : Writes src b) :
    Reads src (fun x => decide (decodeNat (a x) = decodeNat (b x))) :=
  let ⟨f, hf, fe⟩ := ha
  let ⟨g, hg, ge⟩ := hb
  ⟨_, polyNatEq hf hg, fun x => by rw [fe, ge]⟩

/-- The padding pays for a polynomially bounded output at each iteration. Its length decreases
whenever the remaining framed input shrinks, even if all outputs are accumulated. -/
private noncomputable def buffer (p : Polynomial ℕ) (c todo out : Bits) : Bits :=
  packet c (packet todo (packet (List.replicate ((X * p).eval (c ++ todo).length) false) out))

private theorem writes_buffer {α : Type} {src c todo out : α → Bits} (p : Polynomial ℕ)
    (hc : Writes src c) (ht : Writes src todo) (ho : Writes src out) :
    Writes src (fun x => buffer p (c x) (todo x) (out x)) :=
  hc.pair (ht.pair (((hc.append ht).apply (polySize (X * p))).pair ho))

private def checkedStep (f : Bits → Bits) (s : Bits) : Bits :=
  if (f s).length ≤ s.length then f s else s

private theorem poly_checkedStep {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (checkedStep f) := by
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  unfold checkedStep
  simpa only [Function.comp_def, id_eq, decide_eq_true_eq] using
    polyIte ((polyPair hi hf).comp polyLengthLe) hf hi

private noncomputable def emitStep (p : Polynomial ℕ) (f : Bits → Bits) (rev : Bool) (s : Bits) :
    Bits :=
  let c := firstFrame s
  let todo := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame (afterFrame s))
  let piece := f (packet c todo)
  if todo.isEmpty then s
  else buffer p c (afterFrame todo) (if rev then piece ++ out else out ++ piece)

private theorem poly_emitStep (p : Polynomial ℕ) {f : Bits → Bits}
    (hf : IsPolyTime f) (rev : Bool) : IsPolyTime (emitStep p f rev) := by
  let inp := Writes.input (id : Bits → Bits)
  let hc := inp.apply polyFirstFrame
  let ht := (inp.apply polyAfterFrame).apply polyFirstFrame
  let ho := ((inp.apply polyAfterFrame).apply polyAfterFrame).apply polyAfterFrame
  let hp := (hc.pair ht).apply hf
  cases rev
  · obtain ⟨g, hg, he⟩ := Writes.branch (ht.read polyIsEmpty) inp
      (writes_buffer p hc (ht.apply polyAfterFrame) (ho.append hp))
    exact (funext he : g = emitStep p f false) ▸ hg
  · obtain ⟨g, hg, he⟩ := Writes.branch (ht.read polyIsEmpty) inp
      (writes_buffer p hc (ht.apply polyAfterFrame) (hp.append ho))
    exact (funext he : g = emitStep p f true) ▸ hg

private def collect {α : Type} (f : Bits → Bits) (rev : Bool) (c : Bits) (code : α → Bits) :
    List α → Bits
  | [] => []
  | a :: as =>
    let piece := f (packet c (frames code (a :: as)))
    if rev then collect f rev c code as ++ piece else piece ++ collect f rev c code as

private theorem polynomial_collect {f : Bits → Bits} (hf : IsPolyTime f) (rev : Bool) :
    ∃ g : Bits → Bits, IsPolyTime g ∧
      ∀ (α : Type) (code : α → Bits) c xs, g (packet c (frames code xs)) =
        collect f rev c code xs := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let q := p.comp (C 2 * X + 1)
  let step := checkedStep (emitStep q f rev)
  have hstep : IsPolyTime step := poly_checkedStep (poly_emitStep q hf rev)
  have hi := hstep.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero]
    unfold step checkedStep
    split <;> omega)
  let init := fun s : Bits => buffer q (firstFrame s) (afterFrame s) []
  have hinit : IsPolyTime init := by
    obtain ⟨g, hg, he⟩ := writes_buffer q
      ((Writes.input (id : Bits → Bits)).apply polyFirstFrame)
      ((Writes.input (id : Bits → Bits)).apply polyAfterFrame) (Writes.const _ [])
    exact (funext he : g = init) ▸ hg
  let output := fun s => afterFrame (afterFrame (afterFrame s))
  refine ⟨_, (hinit.comp hi).comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)),
    ?_⟩
  intro α code c xs
  have advance (a : α) (as : List α) (out : Bits) :
      step (buffer q c (frames code (a :: as)) out) =
        buffer q c (frames code as)
          (if rev then f (packet c (frames code (a :: as))) ++ out
           else out ++ f (packet c (frames code (a :: as)))) := by
    have hnon : (packet (code a) (frames code as)).isEmpty = false := by
      unfold packet
      cases code a <;> rfl
    have hrun : emitStep q f rev (buffer q c (frames code (a :: as)) out) =
        buffer q c (frames code as)
          (if rev then f (packet c (frames code (a :: as))) ++ out
           else out ++ f (packet c (frames code (a :: as)))) := by
      unfold packet at hnon
      simp only [emitStep, buffer, packet, frames_cons, firstFrame_delimit, afterFrame_delimit,
        hnon, Bool.false_eq_true, ↓reduceIte]
    unfold step checkedStep
    rw [hrun]
    apply ite_eq_left
    have hlen : (c ++ frames code as).length + 1 ≤
        (c ++ frames code (a :: as)).length := by
      simp [packet, length_delimit]
    have hmono := MetaMathlibExt.TM2Composition.eval_mono q (Nat.le_of_succ_le hlen)
    have hreserve := Nat.mul_le_mul_right (q.eval (c ++ frames code (a :: as)).length) hlen
    rw [Nat.add_mul, one_mul] at hreserve
    have hcost := hp (packet c (frames code (a :: as)))
    have hb : (packet c (frames code (a :: as))).length ≤
        2 * (c ++ frames code (a :: as)).length + 1 := by
      simp [packet, length_delimit]
      omega
    have hq : (f (packet c (frames code (a :: as)))).length ≤
        q.eval (c ++ frames code (a :: as)).length :=
      hcost.trans (by simpa [q] using MetaMathlibExt.TM2Composition.eval_mono p hb)
    have hmul := Nat.mul_le_mul_left (c ++ frames code as).length hmono
    unfold buffer
    have hroom := (Nat.add_le_add hmul hq).trans hreserve
    simp only [packet, List.length_append, length_delimit, Polynomial.eval_mul,
      Polynomial.eval_X, List.length_replicate] at hroom hlen ⊢
    split <;> simp only [List.length_append] <;> omega
  have run (ys : List α) (k : ℕ) (out : Bits) (hk : ys.length ≤ k) :
      step^[k] (buffer q c (frames code ys) out) =
        buffer q c [] (if rev then collect f rev c code ys ++ out
          else out ++ collect f rev c code ys) := by
    induction ys generalizing k out with
    | nil =>
      have hfix : step (buffer q c [] out) = buffer q c [] out := by
        simp [step, checkedStep, emitStep, buffer, packet]
      cases rev <;> simpa [collect, frames] using (Function.iterate_fixed hfix k)
    | cons a as ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply, advance, ih _ _ (by simpa using hk), collect]
        cases rev <;> simp [List.append_assoc]
  change output (step^[((bitEncode (init (packet c (frames code xs)))).length + 1)]
    (init (packet c (frames code xs)))) = _
  simp only [init, packet, firstFrame_delimit, afterFrame_delimit]
  rw [run]
  · simp [output, buffer, packet]
  · have bound (ys : List α) : ys.length ≤ (frames code ys).length := by
      induction ys with
      | nil => simp [frames]
      | cons a as h =>
        rw [frames_cons, packet, List.length_append, length_delimit]
        simp only [List.length_cons]
        omega
    simp only [length_bitEncode_bits, buffer, packet, List.length_append,
      length_delimit]
    have := bound xs
    omega

private theorem Writes.each {α β : Type} {src c : α → Bits} {xs : α → List β} {code : β → Bits}
    {piece : α × β → Bits} (hc : Writes src c) (hs : Writes src (fun a => frames code (xs a)))
    (hp : Writes (fun z : α × β => packet (c z.1) (code z.2)) piece)
    (rev : Bool) :
    Writes src (fun a =>
      (if rev then (xs a).reverse else xs a).flatMap fun b => piece (a, b)) := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, ge⟩ := hc.pair hs
  have h := (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp hf
  obtain ⟨u, hu, ue⟩ := polynomial_collect h rev
  refine ⟨u ∘ g, hg.comp hu, fun a => ?_⟩
  simp only [Function.comp_apply, ge, ue]
  generalize xs a = ys
  induction ys with
  | nil => cases rev <;> rfl
  | cons y ys ih =>
    have hh : f (delimit (c a) ++ code y) = piece (a, y) := he (a, y)
    simp only [collect, frames_cons, packet, Function.comp_apply, firstFrame_delimit,
      afterFrame_delimit, hh, ih]
    cases rev <;> simp

private theorem frames_flatMap {α β : Type} (code : β → Bits) (f : α → List β) (l : List α) :
    frames code (l.flatMap f) = l.flatMap (fun a => frames code (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [frames, List.flatMap_cons, List.map_append, List.flatten_append] at ih ⊢
    rw [ih]

private theorem Writes.unaryRange {α : Type} {src : α → Bits} {n : α → ℕ}
    (h : Writes src (fun x => List.replicate (n x) false)) :
    Writes src (fun x => frames (fun k => List.replicate k false) (List.range (n x))) := by
  have hp := (Writes.const src []).pair h
  obtain ⟨g, hg, ge⟩ := hp
  obtain ⟨f, hf, fe⟩ := polynomial_collect
    ((polyAfterFrame.comp polyAfterFrame).comp polyDelimit) true
  have emptyFrames (k : ℕ) :
      frames (fun _ : Unit => []) (List.replicate k ()) = List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, frames_cons, ih, List.replicate_succ]; rfl
  refine ⟨f ∘ g, hg.comp hf, fun x => ?_⟩
  simp only [Function.comp_apply, ge]
  rw [← emptyFrames, fe]
  generalize n x = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, collect, ih, List.range_succ]
    simp only [frames_cons, packet, Function.comp_apply, afterFrame_delimit,
      emptyFrames, ↓reduceIte]
    simp [frames, List.map_append, List.flatten_append]

open Cslib.Complexity.Host Cslib.Complexity.Karp MetaMathlibExt.TM2Program in
private theorem unary_binary : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  refine isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (C 710 * X + C 306) rfl ?_
  intro x
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (x.map fun _ => EmitSS.U)
  obtain ⟨w, T, hRun, hOut, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, T, by simpa [S, UnaryNat.component] using hRun, by simpa using hOut⟩

private theorem Writes.encodeLength {α : Type} {src b : α → Bits} (h : Writes src b) :
    Writes src (fun x => encodeNat (b x).length) :=
  h.apply unary_binary

/-! ## Applying the ballot construction to dense CNF -/

open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks marksStep frameMarks_frames)

private def denseLits (φ : CNF) (n : ℕ) : Fin (φ.length + 1) → Fin n → Option Bool :=
  Fin.cases (fun _ => none) (fun i j => ((φ.get i)[j.val]?).join)

private theorem denseLits_correct (φ : CNF) (n : ℕ) (hbound : ∀ c ∈ φ, c.length ≤ n) :
    (∃ v : Fin n → Bool, ∀ i : Fin φ.length, ∃ j, denseLits φ n i.succ j = some (v j)) ↔
      ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨List.ofFn v, ?_⟩
    intro c hc
    obtain ⟨i, hi⟩ := List.get_of_mem hc
    obtain ⟨j, hj⟩ := hv i
    subst c
    have hslot : ((φ.get i)[j.val]?).join = some (v j) := by
      simpa only [denseLits, Fin.cases_succ] using hj
    refine ⟨j.val, v j, ?_, by simp [j.isLt]⟩
    cases he : (φ.get i)[j.val]? with
    | none => rw [he] at hslot; contradiction
    | some l =>
      rw [he, Option.join_some] at hslot
      rw [hslot]
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i => ?_⟩
    obtain ⟨j, b, hj, hb⟩ := ha (φ.get i) (List.get_mem _ _)
    have hlt := (List.getElem?_eq_some_iff.1 hj).1
    have hjn := hlt.trans_le (hbound _ (List.get_mem _ _))
    refine ⟨⟨j, hjn⟩, ?_⟩
    simp only [denseLits, Fin.cases_succ, hj, Option.join_some, List.getD, hb, Option.getD_some]

private def slotBits : Option Bool → Bits
  | none => []
  | some b => [b]

private def grid (φ : CNF) : Bits :=
  packet [] (frames (frames slotBits) φ)

private def liftFrame (s : Bits) : Bits := s.flatMap (fun b => [true, b])

private def denseStep : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, liftFrame (delimit []))
  | some true, b => (none, liftFrame (delimit [!b]))

private def denseScan := scan denseStep (fun _ => []) none

private theorem scan_denseSlots (c : Clause) (tail : Bits) :
    denseScan (c.flatMap encodeSlot ++ tail) = liftFrame (frames slotBits c) ++ denseScan tail := by
  have step (l : Option Bool) (r : Bits) :
      denseScan (encodeSlot l ++ r) = liftFrame (delimit (slotBits l)) ++ denseScan r := by
    rcases l with _ | b
    · rfl
    · cases b <;> rfl
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [List.flatMap_cons, List.append_assoc, step, ih, frames_cons]
    simp [liftFrame, packet, List.flatMap_append, List.append_assoc]

private theorem scan_dense (φ : CNF) :
    denseScan (encodeCNF φ) = frames (frames slotBits) φ := by
  have liftFrame_eq (s : Bits) : liftFrame s ++ [false] = delimit s :=
    (Cslib.Complexity.DenseSAT.Converter.delimit_eq s).symm
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change denseScan (encodeClause c ++ encodeCNF φ) = _
    rw [encodeClause, List.append_assoc, scan_denseSlots]
    change liftFrame (frames slotBits c) ++ (false :: denseScan (encodeCNF φ)) = _
    rw [ih, ← List.singleton_append, ← List.append_assoc, liftFrame_eq, frames_cons]
    rfl

private theorem writes_grid : Writes encodeCNF grid :=
  ((Writes.const encodeCNF []).pair
    ⟨_, polyScan denseStep (fun _ => []) none, scan_dense⟩)

private theorem writes_clauseCount :
    Writes encodeCNF (fun φ => List.replicate (φ.length + 1) false) := by
  have h : Writes encodeCNF (fun φ => frameMarks (grid φ)) :=
    writes_grid.apply (polyScan marksStep (fun _ => []) false)
  have hm (φ : CNF) : frameMarks (grid φ) = List.replicate (φ.length + 1) true := by
    simpa [grid, frames, packet] using frameMarks_frames ([] :: φ.map (frames slotBits))
  have k := h.apply (polySize X)
  simpa [hm] using k

private theorem frameAt_frames {α : Type} (f : α → Bits) (xs : List α) (i : ℕ) :
    frameAt (encodeNat i) (frames f xs) = ((xs[i]?).map f).getD [] := by
  have h : undelimitBlocks (frames f xs) = some (xs.map f) := by
    simpa [frames, List.map_map, Function.comp_def] using
      (undelimitBlocks_flatten_delimit (xs.map f))
  simp [frameAt, h, decode_encodeNat, List.getD, List.getElem?_map]

private theorem grid_lookup (φ : CNF) (n : ℕ) (i : Fin (φ.length + 1)) (j : Fin n) :
    frameAt (encodeNat j.val) (frameAt (encodeNat i.val) (grid φ)) =
      slotBits (denseLits φ n i j) := by
  have hg : grid φ = frames (frames slotBits) ([] :: φ) := by simp [grid]; rfl
  rw [hg, frameAt_frames]
  refine Fin.cases ?_ (fun i => ?_) i
  · change frameAt (encodeNat j.val) (frames slotBits []) = []
    rw [frameAt_frames]
    simp
  · simp only [Fin.val_succ, List.getElem?_cons_succ, List.getElem?_eq_getElem i.isLt,
      Option.map_some, Option.getD_some, frameAt_frames, denseLits, Fin.cases_succ]
    cases (φ.get i)[j.val]? <;> rfl

private abbrev Tag := Bool × ℕ × Fin 8

private def tag {m n : ℕ} (a : Alt m n) : Tag :=
  match a.1 with
  | .inl i => (false, i.val, a.2)
  | .inr j => (true, j.val, a.2)

private def tagBits (a : Tag) : Bits :=
  packet [a.1] (packet (encodeNat a.2.1) (encodeNat a.2.2.val))

private def tagName (a : Tag) : ℕ := 16 * a.2.1 + (if a.1 then 8 else 0) + a.2.2.val

private theorem tag_name {m n : ℕ} (a : Alt m n) : tagName (tag a) = name a := by
  rcases a with ⟨i | i, s⟩ <;> rfl

private theorem tag_injective {m n : ℕ} : Function.Injective (@tag m n) := by
  intro a b h
  exact name_injective (by simpa only [tag_name] using congrArg tagName h)

private def tags (m n : ℕ) : List Tag :=
  ((List.range (m + 1)).flatMap fun i => List.ofFn fun s => (false, i, s)) ++
    ((List.range n).flatMap fun i => List.ofFn fun s => (true, i, s))

private theorem tags_eq (m n : ℕ) : tags m n = (allAlts m n).map tag := by
  have hr (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem <;> simp
  unfold tags allAlts
  rw [← hr (m + 1), ← hr n]
  simp only [List.flatMap_def, List.finRange, List.map_ofFn, List.map_append,
    List.map_flatten, Function.comp_def, tag]

private theorem writes_indexedTags {α : Type} {src : α → Bits} {k : α → ℕ}
    (h : Writes src (fun x => List.replicate (k x) false)) (side : Bool) :
    Writes src (fun x => frames tagBits
      ((List.range (k x)).flatMap fun i => List.ofFn fun s => (side, i, s))) := by
  let pc := fun _ : α => ([] : Bits)
  let code := fun i : ℕ => List.replicate i false
  have piece : Writes (fun z : α × ℕ => packet (pc z.1) (code z.2))
      (fun z => frames tagBits (List.ofFn fun s => (side, z.2, s))) := by
    have hx : Writes (fun z : α × ℕ => packet (pc z.1) (code z.2)) (fun z => code z.2) :=
      Writes.right (Writes.input _)
    have hi : Writes (fun z : α × ℕ => packet (pc z.1) (code z.2))
        (fun z => encodeNat z.2) := by
      simpa [code] using hx.encodeLength
    have hs (s : Fin 8) : Writes (fun z : α × ℕ => packet (pc z.1) (code z.2))
        (fun z => delimit (tagBits (side, z.2, s))) :=
      ((Writes.const _ [side]).pair (hi.pair (Writes.const _ (encodeNat s.val)))).frame
    simpa [frames, List.ofFn_succ, List.append_assoc] using
      (((((((hs 0).append (hs 1)).append (hs 2)).append (hs 3)).append (hs 4)).append
        (hs 5)).append (hs 6)).append (hs 7)
  have h' := (Writes.const src []).each h.unaryRange piece false
  simpa [frames_flatMap] using h'

private theorem writes_tags :
    Writes encodeCNF (fun φ => frames tagBits (tags φ.length (encodeCNF φ).length)) := by
  have hlen : Writes encodeCNF (fun φ => List.replicate (encodeCNF φ).length false) := by
    simpa using (Writes.input encodeCNF).apply (polySize X)
  have h := (writes_indexedTags writes_clauseCount false).append (writes_indexedTags hlen true)
  simpa [tags, frames] using h

private theorem Writes.head {α : Type} {src a : α → Bits} (h : Writes src a) :
    Reads src (fun z => (a z).headD false) :=
  h.read (polyHead (f := id) ⟨Turing.idComputableInPolyTime _⟩)

private theorem Reads.encodedEq {α : Type} {src : α → Bits} {f g : α → ℕ}
    (hf : Writes src (fun x => encodeNat (f x))) (hg : Writes src (fun x => encodeNat (g x))) :
    Reads src (fun x => decide (f x = g x)) := by
  simpa only [decode_encodeNat] using hf.natEq hg

private theorem Reads.encodedLt {α : Type} {src : α → Bits} {f g : α → ℕ}
    (hf : Writes src (fun x => encodeNat (f x))) (hg : Writes src (fun x => encodeNat (g x))) :
    Reads src (fun x => decide (f x < g x)) := by
  simpa only [decode_encodeNat] using hf.natLt hg

private theorem Writes.table {α : Type} {k : ℕ} {src : α → Bits} {f : α → Fin k}
    (hf : Writes src (fun x => encodeNat (f x).val)) (g : Fin k → Bits) :
    Writes src (fun x => g (f x)) := by
  have h (x : α) : frameAt (encodeNat (f x).val) (frames id (List.ofFn g)) = g (f x) := by
    rw [frameAt_frames]
    simp [(f x).isLt]
  simpa only [h] using hf.index (Writes.const src (frames id (List.ofFn g)))

private theorem Reads.table₂ {α : Type} {k l : ℕ} {src : α → Bits} {f : α → Fin k} {g : α → Fin l}
    (hf : Writes src (fun x => encodeNat (f x).val))
    (hg : Writes src (fun x => encodeNat (g x).val)) (r : Fin k → Fin l → Bool) :
    Reads src (fun x => r (f x) (g x)) := by
  let table := fun i => frames id (List.ofFn fun j => [r i j])
  have h := (hg.index (hf.table table)).head
  have he (x : α) : (frameAt (encodeNat (g x).val) (table (f x))).headD false =
      r (f x) (g x) := by
    unfold table
    rw [frameAt_frames]
    simp [(g x).isLt]
  simpa only [he] using h

private theorem Writes.tagSide {α : Type} {src : α → Bits} {a : α → Tag}
    (h : Writes src (fun x => tagBits (a x))) : Reads src (fun x => (a x).1) := by
  exact Writes.head (Writes.left h)

private theorem Writes.tagIndex {α : Type} {src : α → Bits} {a : α → Tag}
    (h : Writes src (fun x => tagBits (a x))) :
    Writes src (fun x => encodeNat (a x).2.1) := Writes.left (Writes.right h)

private theorem Writes.tagSlot {α : Type} {src : α → Bits} {a : α → Tag}
    (h : Writes src (fun x => tagBits (a x))) :
    Writes src (fun x => encodeNat (a x).2.2.val) := Writes.right (Writes.right h)

private theorem Writes.addNat {α : Type} {src : α → Bits} {a b : α → ℕ}
    (ha : Writes src (fun x => encodeNat (a x))) (hb : Writes src (fun x => encodeNat (b x))) :
    Writes src (fun x => encodeNat (a x + b x)) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, ge⟩ := hb
  exact ⟨_, polyEncodeAdd hf hg, fun x => by simp [he, ge, decode_encodeNat]⟩

private theorem Writes.mulNat {α : Type} {src : α → Bits} {a b : α → ℕ}
    (ha : Writes src (fun x => encodeNat (a x))) (hb : Writes src (fun x => encodeNat (b x))) :
    Writes src (fun x => encodeNat (a x * b x)) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, ge⟩ := hb
  exact ⟨_, polyEncodeMul hf hg, fun x => by simp [he, ge, decode_encodeNat]⟩

private theorem Writes.tagName {α : Type} {src : α → Bits} {a : α → Tag}
    (h : Writes src (fun x => tagBits (a x))) :
    Writes src (fun x => bitEncode (tagName (a x))) := by
  have ha := Writes.mulNat (a := fun _ => 16) (Writes.const src (encodeNat 16)) h.tagIndex
  have hb : Writes src (fun x => encodeNat (if (a x).1 then 8 else 0)) := by
    simpa only [apply_ite (f := encodeNat)] using Writes.branch h.tagSide
      (Writes.const src (encodeNat 8)) (Writes.const src (encodeNat 0))
  exact (ha.addNat hb).addNat h.tagSlot

private def tagLits (φ : CNF) (a b : Tag) : Bits :=
  frameAt (encodeNat b.2.1) (frameAt (encodeNat a.2.1) (grid φ))

private def tagAcross (q : Bits) (s t : Fin 8) : Bool :=
  if q.isEmpty then across none s t else across (some (q.headD false)) s t

private def tagFixed (φ : CNF) (a b : Tag) : Bool :=
  if a.1 == b.1 then
    if a.2.1 = b.2.1 then
      if a.1 then
        variableEdges false a.2.2 b.2.2 &&
          !(((a.2.2 == 0) && (b.2.2 == 4)) || ((a.2.2 == 4) && (b.2.2 == 0)))
      else clauseEdges a.2.2 b.2.2
    else between (decide (a.2.1 < b.2.1)) a.2.2 b.2.2
  else if a.1 then !tagAcross (tagLits φ b a) b.2.2 a.2.2
  else tagAcross (tagLits φ a b) a.2.2 b.2.2

private theorem tagFixed_eq (φ : CNF) (n : ℕ) (a b : Alt φ.length n) :
    tagFixed φ (tag a) (tag b) = fixed (denseLits φ n) a b := by
  have h (l : Option Bool) (s t : Fin 8) : tagAcross (slotBits l) s t = across l s t := by
    cases l <;> rfl
  rcases a with ⟨i | i, s⟩ <;> rcases b with ⟨j | j, t⟩
  · simp [tagFixed, tag, fixed, switch, beats, Fin.ext_iff]
  · simp [tagFixed, tag, fixed, switch, beats, tagLits, grid_lookup, h]
  · simp [tagFixed, tag, fixed, switch, beats, tagLits, grid_lookup, h]
  · by_cases hij : i = j
    · subst j
      simp [tagFixed, tag, fixed, switch, beats, Bool.and_comm]
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [tagFixed, tag, fixed, switch, beats, hij, hval]

private theorem reads_tagFixed {α : Type} {src : α → Bits} {φ : α → CNF} {a b : α → Tag}
    (hφ : Writes src (fun x => grid (φ x))) (ha : Writes src (fun x => tagBits (a x)))
    (hb : Writes src (fun x => tagBits (b x))) :
    Reads src (fun x => tagFixed (φ x) (a x) (b x)) := by
  have hSame := ha.tagSide.combine (· == ·) hb.tagSide
  have hEq := Reads.encodedEq ha.tagIndex hb.tagIndex
  have hLt := Reads.encodedLt ha.tagIndex hb.tagIndex
  have hvariable := Reads.table₂ ha.tagSlot hb.tagSlot (fun s t => variableEdges false s t &&
    !(((s == 0) && (t == 4)) || ((s == 4) && (t == 0))))
  have hclause := Reads.table₂ ha.tagSlot hb.tagSlot clauseEdges
  have hbetween : Reads src (fun x =>
      between (decide ((a x).2.1 < (b x).2.1)) (a x).2.2 (b x).2.2) := by
    have h := hLt.branch (Reads.table₂ ha.tagSlot hb.tagSlot (between true))
      (Reads.table₂ ha.tagSlot hb.tagSlot (between false))
    have he (x : α) : (if decide ((a x).2.1 < (b x).2.1) then
        between true (a x).2.2 (b x).2.2 else between false (a x).2.2 (b x).2.2) =
        between (decide ((a x).2.1 < (b x).2.1)) (a x).2.2 (b x).2.2 := by
      cases decide ((a x).2.1 < (b x).2.1) <;> rfl
    simpa only [he] using h
  have hcross {a b : α → Tag} (ha : Writes src (fun x => tagBits (a x)))
      (hb : Writes src (fun x => tagBits (b x))) :
      Reads src (fun x => tagAcross (tagLits (φ x) (a x) (b x)) (a x).2.2 (b x).2.2) := by
    have hq : Writes src (fun x => tagLits (φ x) (a x) (b x)) :=
      hb.tagIndex.index (ha.tagIndex.index hφ)
    have h := (hq.read polyIsEmpty).branch (Reads.table₂ ha.tagSlot hb.tagSlot (across none))
      (hq.head.branch (Reads.table₂ ha.tagSlot hb.tagSlot (across (some true)))
        (Reads.table₂ ha.tagSlot hb.tagSlot (across (some false))))
    have e (q : Bits) (s t : Fin 8) : (if q.headD false then
        across (some true) s t else across (some false) s t) =
          across (some (q.headD false)) s t := by
      cases q.headD false <;> rfl
    simpa only [tagAcross, e] using h
  have hh := hSame.branch (hEq.branch (ha.tagSide.branch hvariable hclause) hbetween)
    (ha.tagSide.branch (hcross hb ha).not (hcross ha hb))
  simpa only [tagFixed, decide_eq_true_eq] using hh

private theorem reads_tagEq {α : Type} {src : α → Bits} {a b : α → Tag}
    (ha : Writes src (fun x => tagBits (a x))) (hb : Writes src (fun x => tagBits (b x))) :
    Reads src (fun x => a x == b x) := by
  have ht := Reads.encodedEq ha.tagIndex hb.tagIndex
  have hslot := Reads.table₂ ha.tagSlot hb.tagSlot (· == ·)
  have hh := (ha.tagSide.combine (· == ·) hb.tagSide).combine (· && ·)
    (ht.combine (· && ·) hslot)
  have he (x : α) : (((a x).1 == (b x).1) &&
      (decide ((a x).2.1 = (b x).2.1) && ((a x).2.2 == (b x).2.2))) = (a x == b x) := by
    rw [Bool.eq_iff_iff]
    rcases a x with ⟨u, i, s⟩
    rcases b x with ⟨v, j, t⟩
    simp [beq_iff_eq]
  simpa only [he] using hh

open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private def allTags (φ : CNF) : List Tag := tags φ.length (encodeCNF φ).length

private def tagRest (φ : CNF) (a b : Tag) : List Tag :=
  (allTags φ).filter fun t => t != a && t != b

private def tagPair (φ : CNF) (a b : Tag) : List (List ℕ) :=
  let names := (tagRest φ a b).map tagName
  [tagName a :: tagName b :: names, names.reverse ++ [tagName a, tagName b]]

private def emitForPair (φ : CNF) (a b : Tag) : Bits :=
  if tagFixed φ a b then bitEncode (tagPair φ a b) else []

private theorem encode_map_eq_flatMap {α β : Type} [BitstringEncoding β]
    (f : α → β) (l : List α) :
    bitEncode (l.map f) = l.flatMap fun a => delimit (bitEncode (f a)) := by
  simp [bitEncode_eq_flatMap, List.flatMap_map]

private theorem encode_flatMap_eq {α β : Type} [BitstringEncoding β]
    (f : α → List β) (l : List α) : bitEncode (l.flatMap f) = l.flatMap (bitEncode ∘ f) := by
  simp [bitEncode_eq_flatMap, List.flatMap_assoc, Function.comp_def]

private theorem emit_pair {α : Type} {src : α → Bits} {φ : α → CNF} {a b : α → Tag}
    (hc : Writes src (fun x => grid (φ x)))
    (ht : Writes src (fun x => frames tagBits (allTags (φ x))))
    (ha : Writes src (fun x => tagBits (a x)))
    (hb : Writes src (fun x => tagBits (b x))) :
    Writes src (fun x => emitForPair (φ x) (a x) (b x)) := by
  let c := fun x => packet (tagBits (a x)) (tagBits (b x))
  let piece := fun x t =>
    if t != a x && t != b x then delimit (bitEncode (tagName t)) else []
  have h := Writes.input (fun z : α × Tag => packet (c z.1) (tagBits z.2))
  have hz := Writes.right h
  have hleft := Writes.left h
  have hpiece : Writes (fun z : α × Tag => packet (c z.1) (tagBits z.2))
      (fun z => piece z.1 z.2) :=
    Writes.branch ((reads_tagEq hz (Writes.left hleft)).not.combine (· && ·)
      (reads_tagEq hz (Writes.right hleft)).not) (Writes.frame (Writes.tagName hz))
      (Writes.const _ [])
  have hlist (x : α) (l : List Tag) :
      l.flatMap (piece x) = bitEncode
        ((l.filter fun t => t != a x && t != b x).map tagName) := by
    induction l with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      unfold piece
      split <;> simp [bitEncode_cons]
  have front := (ha.pair hb).each ht hpiece false
  have back := (ha.pair hb).each ht hpiece true
  simp only [Bool.false_eq_true, ↓reduceIte, hlist] at front
  simp only [↓reduceIte, hlist, List.filter_reverse, List.map_reverse] at back
  have ends := ha.tagName.frame.append hb.tagName.frame
  refine Writes.branch (reads_tagFixed hc ha hb) ?_ (Writes.const _ [])
  have joined := (ends.append front).frame.append (back.append ends).frame
  simpa [tagPair, tagRest, bitEncode_cons, bitEncode_eq_flatMap, List.flatMap_append,
    List.append_assoc] using joined

private theorem emit_ballots :
    Writes encodeCNF (fun φ =>
      (allTags φ).flatMap fun a => (allTags φ).flatMap fun b => emitForPair φ a b) := by
  let c := fun φ : CNF => packet (grid φ) (frames tagBits (allTags φ))
  let d := fun z : CNF × Tag => packet (c z.1) (tagBits z.2)
  let x := Writes.input (fun z : CNF × Tag => packet (c z.1) (tagBits z.2))
  let y := Writes.input (fun z : (CNF × Tag) × Tag => packet (d z.1) (tagBits z.2))
  have inner : Writes d (fun z : CNF × Tag =>
      (allTags z.1).flatMap fun b => emitForPair z.1 z.2 b) := by
    have hctx := Writes.left y
    have htable := Writes.left hctx
    have h := Writes.each x (Writes.right (Writes.left x))
      (emit_pair (φ := fun z : (CNF × Tag) × Tag => z.1.1)
        (a := fun z => z.1.2) (b := fun z => z.2)
        (Writes.left htable) (Writes.right htable) (Writes.right hctx) (Writes.right y)) false
    simpa using h
  have h := (writes_grid.pair writes_tags).each writes_tags inner false
  simpa [allTags] using h

private theorem ballot_tags (φ : CNF) :
    (allTags φ).flatMap (fun a => (allTags φ).flatMap (fun b => emitForPair φ a b)) =
      bitEncode (election (denseLits φ (encodeCNF φ).length)).2.1 := by
  have pair_eq (a b : Alt φ.length (encodeCNF φ).length) :
      emitForPair φ (tag a) (tag b) =
        bitEncode ((if fixed (denseLits φ (encodeCNF φ).length) a b then pairBallots a b
          else []).map (List.map name)) := by
    rw [emitForPair, tagFixed_eq]
    split <;> rename_i he
    · have hfilter : tagRest φ (tag a) (tag b) = (rest a b).map tag := by
        unfold tagRest allTags rest
        rw [tags_eq, List.filter_map]
        congr 2
        funext t
        rw [Bool.eq_iff_iff]
        simp [bne_iff_ne, tag_injective.eq_iff]
      simp [tagPair, hfilter, tag_name, List.map_map, Function.comp_def, pairBallots,
        List.map_reverse, List.reverse_cons, List.append_assoc]
    · rfl
  unfold allTags
  rw [tags_eq]
  unfold election ballots ballotsFrom
  simp only [List.flatMap_map, List.map_flatMap, Function.comp_def, encode_flatMap_eq, pair_eq]

private theorem emit_election :
    Writes encodeCNF (fun φ => bitEncode (election (denseLits φ (encodeCNF φ).length))) := by
  let x := Writes.input (fun z : CNF × Tag => packet [] (tagBits z.2))
  have h := Writes.each (Writes.const encodeCNF []) writes_tags
    (Writes.frame (Writes.tagName (Writes.right x))) false
  have hc :
      Writes encodeCNF (fun φ => bitEncode ((allAlts φ.length (encodeCNF φ).length).map name)) := by
    simpa [allTags, tags_eq, List.flatMap_map, tag_name, encode_map_eq_flatMap] using h
  have hb := emit_ballots
  simp only [ballot_tags] at hb
  exact hc.pair (hb.pair (Writes.const _ (bitEncode (0 : ℕ))))

private theorem dense_election_correct (φ : CNF) :
    (∃ a, cnfSat φ a) ↔
      secondOrderCopelandManipulationDec
        (bitEncode (election (denseLits φ (encodeCNF φ).length))) = true := by
  classical
  rw [secondOrderCopelandManipulationDec, bitDecode_bitEncode, decide_eq_true_iff,
    and_iff_right (election_wellFormed _), election_feasible _ (fun _ => rfl)]
  apply (denseLits_correct φ _ ?_).symm
  intro c hc
  have hmem : c ∈ decodeAux (encodeCNF φ) [] := by
    change c ∈ decodeCNF (encodeCNF φ)
    simpa [decodeCNF_encodeCNF] using hc
  simpa using length_le_of_mem_decodeAux _ _ c hmem

open Cslib.Complexity.CookLevin.Hardness Turing in
private theorem canonicalDenseSat :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ x,
      ∃ φ, f x = encodeCNF φ ∧ (Cslib.CookLevin.satDec x = true ↔ ∃ a, cnfSat φ a) := by
  obtain ⟨p, R, ⟨M⟩, hR⟩ := Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  let V : TM2ComputableInPolyTime Verifier.pairEncode (fun b : Bool => [b]) (R ∘ id) :=
    TM2Composition.compComputable ToCanonical.computable M
  refine ⟨red V p, isPolyTime_red V p, fun x => ?_⟩
  have hφ : ∃ φ, red V p x = encodeCNF φ := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := hφ
  refine ⟨φ, hφ, ?_⟩
  have h := v_correct V (R := fun a y => R (a, y) = true)
    (L' := fun a => Cslib.CookLevin.satDec a = true) (fun _ => Iff.rfl) hR x
  rw [h, SAT, hφ, decodeCNF_encodeCNF]

/-- **SAT reduces to SECOND-ORDER COPELAND MANIPULATION (unique winner).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bartholdi, Tovey and Trick (1989), Theorems 2 and 3. -/
public theorem satDec_polyManyOneRed_secondOrderCopelandManipulation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec secondOrderCopelandManipulationDec
    := by
  obtain ⟨f, hf, he⟩ := canonicalDenseSat
  obtain ⟨g, hg, ge⟩ := emit_election
  refine ⟨g ∘ f, hf.comp hg, fun x => Bool.eq_iff_iff.2 ?_⟩
  obtain ⟨φ, hx, hs⟩ := he x
  rw [Function.comp_apply, hx, ge]
  exact hs.trans (dense_election_correct φ)

end MetaMathlibExt.Complexity.NPComplete.SecondOrderCopelandManipulation
