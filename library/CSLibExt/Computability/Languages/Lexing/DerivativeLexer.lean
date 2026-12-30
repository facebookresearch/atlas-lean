/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Lexing.MaximalMunch
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Find

/-!
# A derivative-based maximal-munch lexer

A rule pairs a regular expression with a label. The lexer compares prefix lengths
first and rule indices second. Its output includes any input left at the first
position without a nonempty match.
-/

@[expose] public section

namespace Cslib.Language.Lexing

variable {α Label : Type*} {rules : List (RegularExpression α × Label)}
  {w p rest : List α} {label : Label}

section Matching

variable [DecidableEq α]

/-- Greatest length of a matching prefix, defaulting to zero if none match. -/
def longestLength (rules : List (RegularExpression α × Label)) (w : List α) : ℕ :=
  Nat.findGreatest (fun n ↦ ∃ i : Fin rules.length, rules[i].1.rmatch (w.take n) = true) w.length

/-- Select a longest matching prefix, the label of the first rule matching it,
and the remaining suffix. A successful match can have length zero. Each prefix
test uses `RegularExpression.rmatch`, which takes successive derivatives and
checks nullability at the end.

Source: J. A. Brzozowski, "Derivatives of regular expressions", *Journal of the ACM*
11(4):481–494, 1964 (not read; unverified). -/
def maxPref (rules : List (RegularExpression α × Label)) (w : List α) :
    Option ((List α × Label) × List α) :=
  let n := longestLength rules w
  (Fin.find? fun i : Fin rules.length ↦ rules[i].1.rmatch (w.take n)).map
    fun i ↦ ((w.take n, rules[i].2), w.drop n)

private theorem firstMatch_iff (i : Fin rules.length) :
    (Fin.find? fun j : Fin rules.length ↦ rules[j].1.rmatch p) = some i ↔
      p ∈ rules[i].1.matches' ∧ ∀ j : Fin rules.length, p ∈ rules[j].1.matches' → i ≤ j := by
  rw [← Option.mem_def, Fin.mem_find?_iff]
  simp only [RegularExpression.rmatch_iff_matches']
  exact and_congr_right fun _ ↦ ⟨fun h j hj ↦ le_of_not_gt fun hji ↦ h j hji hj,
    fun h j hji hj ↦ (h j hj).not_gt hji⟩

/-- A successful selection splits the input at a maximal matching length and
uses the earliest matching rule, even if only the empty word matches. -/
theorem maxPref_eq_some_iff :
    maxPref rules w = some ((p, label), rest) ↔
      rest = w.drop p.length ∧ p = w.take p.length ∧
        ∃ i : Fin rules.length, rules[i].2 = label ∧ p ∈ rules[i].1.matches' ∧
          (∀ j : Fin rules.length, p ∈ rules[j].1.matches' → i ≤ j) ∧
          ∀ (n : Fin (w.length + 1)) (j : Fin rules.length),
            w.take n ∈ rules[j].1.matches' → (n : ℕ) ≤ p.length := by
  simp only [maxPref, Option.map_eq_some_iff, Prod.mk.injEq, firstMatch_iff]
  constructor
  · rintro ⟨i, ⟨hm, hfirst⟩, ⟨rfl, rfl⟩, rfl⟩
    have hle : longestLength rules w ≤ w.length := Nat.findGreatest_le _
    rw [List.length_take, Nat.min_eq_left hle]
    refine ⟨rfl, rfl, i, rfl, hm, hfirst, ?_⟩
    intro n j hj
    exact Nat.le_findGreatest (Nat.le_of_lt_succ n.isLt)
      ⟨j, (RegularExpression.rmatch_iff_matches' _ _).mpr hj⟩
  · rintro ⟨rfl, hp, i, rfl, hm, hfirst, hlong⟩
    have hlen : longestLength rules w = p.length := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨(List.prefix_iff_eq_take.mpr hp).length_le, fun _ ↦ ⟨i, ?_⟩, ?_⟩
      · rwa [← hp, RegularExpression.rmatch_iff_matches']
      · rintro n hn hle ⟨j, hj⟩
        exact hn.not_ge (hlong ⟨n, Nat.lt_succ_of_le hle⟩ j
          ((RegularExpression.rmatch_iff_matches' _ _).mp hj))
    rw [hlen, ← hp]
    exact ⟨i, ⟨hm, hfirst⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Selection fails exactly when no rule matches any prefix, including the empty one. -/
theorem maxPref_eq_none_iff :
    maxPref rules w = none ↔
      ∀ (q : List α) (i : Fin rules.length), q <+: w → q ∉ rules[i].1.matches' := by
  simp only [maxPref, Option.map_eq_none_iff, Fin.find?_eq_none_iff,
    ← Bool.not_eq_true, RegularExpression.rmatch_iff_matches']
  constructor
  · intro h q i hq hm
    rw [List.prefix_iff_eq_take.mp hq] at hm
    obtain ⟨j, hj⟩ := Nat.findGreatest_spec
      (P := fun n ↦ ∃ j : Fin rules.length, rules[j].1.rmatch (w.take n) = true)
      hq.length_le ⟨i, (RegularExpression.rmatch_iff_matches' _ _).mpr hm⟩
    exact h j ((RegularExpression.rmatch_iff_matches' _ _).mp hj)
  · exact fun h i ↦ h _ i (List.take_prefix _ _)

/-- The first token and remaining input. A match of length zero supplies no token. -/
def firstToken? (rules : List (RegularExpression α × Label)) (w : List α) :
    Option ((List α × Label) × List α) :=
  (maxPref rules w).filter fun t ↦ !t.1.1.isEmpty

/-- The derivative search selects precisely a maximal-munch first token and the
suffix after it, by `maxPref_eq_some_iff` and `isMaximalMunchToken_iff`. -/
theorem firstToken?_eq_some_iff :
    firstToken? rules w = some ((p, label), rest) ↔
      IsMaximalMunchToken rules w p label ∧ rest = w.drop p.length := by
  rw [firstToken?, Option.filter_eq_some_iff, maxPref_eq_some_iff, isMaximalMunchToken_iff]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.isEmpty_iff]
  tauto

private theorem firstToken?_eq_none_iff :
    firstToken? rules w = none ↔ ∀ p l, ¬ IsMaximalMunchToken rules w p l := by
  constructor
  · intro h p l hm
    have he := firstToken?_eq_some_iff.mpr ⟨hm, rfl⟩
    rw [h] at he
    contradiction
  · intro h
    cases he : firstToken? rules w with
    | none => rfl
    | some t =>
      obtain ⟨⟨p, l⟩, u⟩ := t
      exact (h p l (firstToken?_eq_some_iff.mp he).1).elim

end Matching

/-- Maximal-munch lexing with a remainder. Each nonempty step uses the first token
specified by `IsMaximalMunchToken`. At the stopping point all unconsumed input is
returned and there is no such token.

Source: D. Egolf, S. Lasser and K. Fisher, "Verbatim: a verified lexer generator",
*IEEE Security and Privacy Workshops (LangSec)*, 2021,
<https://raw.githubusercontent.com/gangtan/LangSec-papers-and-slides/main/langsec21/papers/Egolf_LangSec21.pdf>:
    - Section II.C and Figure 4 (the maximal munch specification);
    - Section II.D (Brzozowski derivatives and nullability);
    - Section III (the matcher, max_pref, lex0 and lex);
    - Section IV (termination by accessibility);
    - Section V (soundness under rules_are_unambiguous, uniqueness, and completeness from
      soundness and uniqueness) (not read; unverified). -/
def IsLexing (rules : List (RegularExpression α × Label)) :
    List α → List (List α × Label) → List α → Prop
  | w, [], rest => w = rest ∧ ∀ p l, ¬ IsMaximalMunchToken rules w p l
  | w, (p, l) :: ts, rest =>
      IsMaximalMunchToken rules w p l ∧ IsLexing rules (w.drop p.length) ts rest

/-- With empty remainder the specification is full maximal-munch tokenization. -/
theorem isLexing_nil_remainder_iff {ts : List (List α × Label)} :
    IsLexing rules w ts [] ↔ IsMaximalMunchTokenization rules w ts := by
  induction ts generalizing w with
  | nil =>
    rw [IsLexing, isMaximalMunchTokenization_nil_iff]
    refine ⟨And.left, ?_⟩
    rintro rfl
    exact ⟨rfl, fun p l hp ↦ hp.1 (List.eq_nil_of_prefix_nil hp.2.1)⟩
  | cons t ts ih =>
    obtain ⟨p, l⟩ := t
    rw [IsLexing, isMaximalMunchTokenization_cons_iff, ih]

variable [DecidableEq α]

/-- Read maximal-munch tokens until the input ends or no nonempty prefix matches.
The second output is the entire unprocessed suffix. -/
def lex (rules : List (RegularExpression α × Label)) (w : List α) :
    List (List α × Label) × List α :=
  match _h : firstToken? rules w with
  | none => ([], w)
  | some ((p, l), u) =>
    let out := lex rules u
    ((p, l) :: out.1, out.2)
termination_by w.length
decreasing_by
  obtain ⟨hm, rfl⟩ := firstToken?_eq_some_iff.mp _h
  rw [List.length_drop]
  have := List.length_pos_iff.mpr hm.1
  have := hm.2.1.length_le
  omega

variable {ts : List (List α × Label)}

private theorem lex_cons_iff :
    lex rules w = ((p, label) :: ts, rest) ↔
      ∃ u, firstToken? rules w = some ((p, label), u) ∧ lex rules u = (ts, rest) := by
  rw [lex]
  split
  next h => simp [h]
  next q l u h => simp [h, Prod.ext_iff, and_assoc]

/-- Soundness and completeness of the derivative lexer when each label determines
one regular expression. Identical rules may occur more than once. The hypothesis
retains the restriction on the rule format, though priority by index already resolves
all ties and the proof does not use it.

Source: D. Egolf, S. Lasser and K. Fisher, "Verbatim: a verified lexer generator",
*IEEE Security and Privacy Workshops (LangSec)*, 2021,
<https://raw.githubusercontent.com/gangtan/LangSec-papers-and-slides/main/langsec21/papers/Egolf_LangSec21.pdf>:
    - Section II.C and Figure 4 (the maximal munch specification);
    - Section II.D (Brzozowski derivatives and nullability);
    - Section III (the matcher, max_pref, lex0 and lex);
    - Section IV (termination by accessibility);
    - Section V (soundness under rules_are_unambiguous, uniqueness, and completeness from
      soundness and uniqueness) (not read; unverified).

Source: J. A. Brzozowski, "Derivatives of regular expressions", *Journal of the ACM*
11(4):481–494, 1964 (not read; unverified). -/
theorem lex_eq_iff_isLexing
    (_hlabels : ∀ l r s, (r, l) ∈ rules → (s, l) ∈ rules → r = s) :
    lex rules w = (ts, rest) ↔ IsLexing rules w ts rest := by
  induction ts generalizing w with
  | nil =>
    rw [IsLexing, ← firstToken?_eq_none_iff, lex]
    split
    next h => simp [h]
    next q l u h => simp [h]
  | cons t ts ih =>
    obtain ⟨p, l⟩ := t
    rw [lex_cons_iff, IsLexing]
    simp only [firstToken?_eq_some_iff, ih, and_assoc, exists_and_left, exists_eq_left]

omit [DecidableEq α] in
/-- When each label determines one regular expression, the token list and the
remainder are jointly unique, since `lex_eq_iff_isLexing` identifies each pair with
the value of `lex`. -/
theorem isLexing_unique
    (hlabels : ∀ l r s, (r, l) ∈ rules → (s, l) ∈ rules → r = s)
    {us : List (List α × Label)} {u : List α}
    (ht : IsLexing rules w ts rest) (hu : IsLexing rules w us u) :
    (ts, rest) = (us, u) := by
  classical
  exact ((lex_eq_iff_isLexing hlabels).mpr ht).symm.trans ((lex_eq_iff_isLexing hlabels).mpr hu)

end Cslib.Language.Lexing
