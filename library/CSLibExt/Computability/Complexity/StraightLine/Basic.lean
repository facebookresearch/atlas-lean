/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Grammar-compressed strings
-/
module

public import Mathlib.Data.List.Basic
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Grammar-compressed strings

A straight-line grammar over the alphabet `ℕ` is a list of rules, each a list of symbols. The
symbol `(x, 0)` is the nonterminal `x`, which stands for the string of rule `x` when `x` is
smaller than the index of the rule that uses it and for the empty string otherwise; the symbol
`(a, ℓ)` with `ℓ ≥ 1` is the letter `a` repeated `ℓ` times. The string of a rule is the
concatenation of the strings of its symbols. A grammar of `m` rules can describe strings of
length exponential in `m`.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine

/-! ### Recursion over a list of rules -/

/-- **Recursion over a list of rules.** The list with one entry for every rule, where the entry of a
rule is `step` applied to the entries of the earlier rules and to the rule itself. -/
def ruleRec {β γ : Type*} (step : List β → γ → β) (l : List γ) : List β :=
  l.foldl (fun acc b => acc ++ [step acc b]) []

section RuleRec

variable {β γ : Type*} (step : List β → γ → β)

theorem ruleRec_snoc (l : List γ) (b : γ) :
    ruleRec step (l ++ [b]) = ruleRec step l ++ [step (ruleRec step l) b] := by
  simp [ruleRec]

theorem length_ruleRec (l : List γ) : (ruleRec step l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih => simp [ruleRec_snoc, ih]

-- Appending rules keeps the entries of the existing rules.
theorem getD_ruleRec_append (l m : List γ) (d : β) {i : ℕ} (hi : i < l.length) :
    (ruleRec step (l ++ m)).getD i d = (ruleRec step l).getD i d := by
  induction m using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton m b ih =>
    rw [← List.append_assoc, ruleRec_snoc, List.getD_append _ _ _ _ (by
      rw [length_ruleRec, List.length_append]; omega), ih]

theorem getD_ruleRec_snoc (l : List γ) (b : γ) (d : β) :
    (ruleRec step (l ++ [b])).getD l.length d = step (ruleRec step l) b := by
  rw [ruleRec_snoc, List.getD_append_right _ _ _ _ (length_ruleRec step l).le, length_ruleRec,
    Nat.sub_self, List.getD_cons_zero]

-- The entry of a rule, from the entries of the earlier rules.
theorem getD_ruleRec (l : List γ) (b : γ) (d : β) {i : ℕ} (hi : i < l.length) :
    (ruleRec step l).getD i d = step (ruleRec step (l.take i)) (l.getD i b) := by
  have e : l = (l.take i ++ [l.getD i b]) ++ l.drop (i + 1) := by
    rw [List.getD_eq_getElem _ _ hi, List.append_assoc, List.singleton_append,
      List.cons_getElem_drop_succ, List.take_append_drop]
  have h := getD_ruleRec_snoc step (l.take i) (l.getD i b) d
  rw [List.length_take_of_le hi.le] at h
  conv_lhs => rw [e]
  rw [getD_ruleRec_append _ _ _ _ (by simp; omega), h]

end RuleRec

/-! ### Grammars and their strings -/

/-- **Symbols.** The symbol `(x, 0)` is the nonterminal `x`; the symbol `(a, ℓ)` with `ℓ ≥ 1` is
the letter `a` repeated `ℓ` times. -/
abbrev Sym := ℕ × ℕ

/-- **Straight-line grammars**: lists of rules, each a list of symbols. -/
abbrev Grammar := List (List Sym)

/-- **The string of a symbol**, given the strings `ss` of the earlier rules: the string of rule
`x` for the nonterminal `(x, 0)` (empty when `x` is not an earlier rule), and `ℓ` copies of the
letter `a` for the symbol `(a, ℓ)` with `ℓ ≥ 1`. -/
def symEval (ss : List (List ℕ)) (s : Sym) : List ℕ :=
  if s.2 = 0 then ss.getD s.1 [] else List.replicate s.2 s.1

/-- **The string of a rule body**: the concatenation of the strings of its symbols. -/
def bodyEval (ss : List (List ℕ)) (b : List Sym) : List ℕ :=
  b.flatMap (symEval ss)

/-- **The strings of the rules of a grammar**, in order. -/
def evals (G : Grammar) : List (List ℕ) := ruleRec bodyEval G

/-- **The string of a rule**: the string of rule `i` of the grammar `G`, and the empty string
when `G` has no rule `i`. -/
def eval (G : Grammar) (i : ℕ) : List ℕ :=
  (evals G).getD i []

theorem evals_snoc (G : Grammar) (b : List Sym) :
    evals (G ++ [b]) = evals G ++ [bodyEval (evals G) b] :=
  ruleRec_snoc bodyEval G b

private theorem length_evals (G : Grammar) : (evals G).length = G.length :=
  length_ruleRec bodyEval G

theorem eval_of_length_le {G : Grammar} {i : ℕ} (hi : G.length ≤ i) : eval G i = [] :=
  List.getD_eq_default _ _ (by rwa [length_evals])

-- Appending rules does not change the strings of the existing rules.
theorem eval_append_left (G H : Grammar) {i : ℕ} (hi : i < G.length) :
    eval (G ++ H) i = eval G i :=
  getD_ruleRec_append bodyEval G H [] hi

theorem eval_snoc_self (G : Grammar) (b : List Sym) :
    eval (G ++ [b]) G.length = bodyEval (evals G) b :=
  getD_ruleRec_snoc bodyEval G b []

theorem eval_eq_bodyEval (G : Grammar) {i : ℕ} (hi : i < G.length) :
    eval G i = bodyEval (evals (G.take i)) (G.getD i []) :=
  getD_ruleRec bodyEval G [] [] hi

theorem getD_evals (G : Grammar) (i : ℕ) : (evals G).getD i [] = eval G i := rfl

theorem symEval_nt (G : Grammar) {x : ℕ} : symEval (evals G) (x, 0) = eval G x := by
  simp [symEval, eval]

theorem symEval_take (G : Grammar) {i y : ℕ} (hy : y < i) :
    symEval (evals (G.take i)) (y, 0) = eval G y := by
  rw [symEval_nt]
  by_cases hi : i ≤ G.length
  · conv_rhs => rw [← List.take_append_drop i G]
    rw [eval_append_left _ _ (by simp; omega)]
  · rw [List.take_of_length_le (by omega)]

/-! ### The strings of symbols -/

/-- **The string of a symbol in a grammar** `G`: the string of rule `x` for the nonterminal
`(x, 0)`, and `ℓ` copies of the letter `a` for the letter symbol `(a, ℓ)`. -/
def symStr (G : Grammar) (s : Sym) : List ℕ := symEval (evals G) s

theorem symStr_nt (G : Grammar) (x : ℕ) : symStr G (x, 0) = eval G x := symEval_nt G

theorem symStr_letter (G : Grammar) {s : Sym} (hs : s.2 ≠ 0) :
    symStr G s = List.replicate s.2 s.1 := by
  simp [symStr, symEval, hs]

theorem symStr_append {G : Grammar} (H : Grammar) {s : Sym} (hs : s.2 = 0 → s.1 < G.length) :
    symStr (G ++ H) s = symStr G s := by
  by_cases h0 : s.2 = 0
  · obtain ⟨x, l⟩ := s
    obtain rfl : l = 0 := h0
    rw [symStr_nt, symStr_nt, eval_append_left _ _ (hs rfl)]
  · rw [symStr_letter _ h0, symStr_letter _ h0]

/-- **Earlier references.** Every nonterminal of rule `k` names an earlier rule. -/
def RefsEarlier (G : Grammar) : Prop := ∀ k < G.length, ∀ s ∈ G.getD k [], s.2 = 0 → s.1 < k

theorem eval_eq_flatMap {G : Grammar} (hG : RefsEarlier G) {k : ℕ} (hk : k < G.length) :
    eval G k = (G.getD k []).flatMap (symStr G) := by
  rw [eval_eq_bodyEval G hk, bodyEval]
  refine List.flatMap_congr fun s hs => ?_
  by_cases h0 : s.2 = 0
  · obtain ⟨x, l⟩ := s
    obtain rfl : l = 0 := h0
    rw [symEval_take G (hG k hk _ hs rfl), symStr_nt]
  · simp [symStr, symEval, h0]

end Cslib.Complexity.StraightLine
