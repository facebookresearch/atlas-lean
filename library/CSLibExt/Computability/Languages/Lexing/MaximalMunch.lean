/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions

/-!
# Maximal-munch lexing with rule priority

A rule pairs a regular expression on an alphabet with a label. Given a rule list and an input,
`IsMaximalMunchToken` selects a nonempty matching prefix of maximum length and takes the label
from the first rule matching that prefix. `IsMaximalMunchTokenization` iterates this selection
and requires consumption of the whole input. If no nonempty prefix matches at a nonempty suffix,
there is no full tokenization starting from that suffix. Rules and labels need not be distinct.
Any two full tokenizations for the same input and rules agree.

## References

* Derek Egolf, Sam Lasser, and Kathleen Fisher, *Verbatim: A Verified Lexer Generator*,
  2021 IEEE Security and Privacy Workshops (SPW; LangSec), pp. 92–100,
  §II.B–C, Figs. 3–4 (`MaxPref`, `FirstToken`, and `Tokens` with empty unprocessed suffix),
  and §V.B (Uniqueness). <https://doi.org/10.1109/SPW53761.2021.00022>
-/

@[expose] public section

namespace Cslib.Language.Lexing

variable {α Label : Type*}

/-- **Maximal-munch first token.** For an ordered list `rules` of regex–label pairs,
`IsMaximalMunchToken rules w p label` holds exactly when `p` is a nonempty prefix of `w` that
matches a rule, no matching prefix of `w` is longer, and `label` belongs to the least-indexed
rule matching `p`. An empty match cannot supply a token. Rule priorities are list positions,
not an order on labels, and repeated rules or labels are allowed.
Source: Egolf, Lasser, and Fisher, *Verbatim: A Verified Lexer Generator*, §II.B–C, Figs. 3–4
(`MaxPref` and `FirstToken`). -/
def IsMaximalMunchToken (rules : List (RegularExpression α × Label)) (w p : List α)
    (label : Label) : Prop :=
  p ≠ [] ∧ p <+: w ∧
    ∃ i : Fin rules.length, rules[i].2 = label ∧ p ∈ rules[i].1.matches' ∧
      (∀ j : Fin rules.length, p ∈ rules[j].1.matches' → i ≤ j) ∧
      ∀ (q : List α) (j : Fin rules.length), q <+: w → q ∈ rules[j].1.matches' → q.length ≤ p.length

/-- **Checking a first token by prefix length.** Equivalently, the nonempty lexeme `p` is
`w.take p.length`, it gets the label of the least-indexed rule matching it, and every prefix
obtained by taking at most `w.length` symbols that matches any rule has length at most
`p.length`. -/
theorem isMaximalMunchToken_iff {rules : List (RegularExpression α × Label)} {w p : List α}
    {label : Label} :
    IsMaximalMunchToken rules w p label ↔
      p ≠ [] ∧ p = w.take p.length ∧
        ∃ i : Fin rules.length, rules[i].2 = label ∧ p ∈ rules[i].1.matches' ∧
          (∀ j : Fin rules.length, p ∈ rules[j].1.matches' → i ≤ j) ∧
          ∀ (n : Fin (w.length + 1)) (j : Fin rules.length),
            w.take (n : ℕ) ∈ rules[j].1.matches' → (n : ℕ) ≤ p.length := by
  constructor
  · rintro ⟨hne, hp, i, hlabel, hm, hfirst, hlong⟩
    refine ⟨hne, List.prefix_iff_eq_take.mp hp, i, hlabel, hm, hfirst, ?_⟩
    intro n j hmatch
    have hle : (n : ℕ) ≤ w.length := Nat.le_of_lt_succ n.isLt
    simpa only [List.length_take, Nat.min_eq_left hle] using
      hlong (w.take n) j (List.take_prefix n w) hmatch
  · rintro ⟨hne, hp, i, hlabel, hm, hfirst, hlong⟩
    refine ⟨hne, List.prefix_iff_eq_take.mpr hp, i, hlabel, hm, hfirst, ?_⟩
    intro q j hq hmatch
    exact hlong ⟨q.length, Nat.lt_succ_of_le hq.length_le⟩ j
      (List.prefix_iff_eq_take.mp hq ▸ hmatch)

/-- **Full maximal-munch tokenization.** The list of lexeme–label pairs tokenizes `w` if the
lexemes exhaust `w` and at each step the lexeme is a longest nonempty prefix of the remaining
input matching any of `rules`, with the label of the first rule matching that lexeme. The empty
output tokenizes exactly the empty input. A nonempty unmatched remainder is not a successful
full tokenization; a shorter match cannot be substituted to make the rest tokenize. The rule
list may be empty, regexes may match the empty word, and neither rules nor labels need be
distinct. Source: Egolf, Lasser, and Fisher, *Verbatim: A Verified Lexer Generator*, §II.C,
Fig. 4 (`Tokens` with empty unprocessed suffix). -/
def IsMaximalMunchTokenization (rules : List (RegularExpression α × Label)) :
    List α → List (List α × Label) → Prop
  | w, [] => w = []
  | w, (p, label) :: ts =>
    ∃ rest, w = p ++ rest ∧ IsMaximalMunchToken rules w p label ∧
      IsMaximalMunchTokenization rules rest ts

/-- **Empty token list.** The empty token list is a full tokenization exactly when no input
remains, regardless of the rules. -/
theorem isMaximalMunchTokenization_nil_iff {rules : List (RegularExpression α × Label)}
    {w : List α} : IsMaximalMunchTokenization rules w [] ↔ w = [] :=
  Iff.rfl

/-- **Removing the first token.** The list `(p, label) :: ts` fully tokenizes `w` exactly
when `(p, label)` is the maximal-munch first token of `w` and `ts` fully tokenizes the
suffix obtained by dropping `p.length` symbols from `w`. -/
theorem isMaximalMunchTokenization_cons_iff {rules : List (RegularExpression α × Label)}
    {w p : List α} {label : Label} {ts : List (List α × Label)} :
    IsMaximalMunchTokenization rules w ((p, label) :: ts) ↔
      IsMaximalMunchToken rules w p label ∧
        IsMaximalMunchTokenization rules (w.drop p.length) ts := by
  constructor
  · rintro ⟨rest, rfl, hfirst, htail⟩
    exact ⟨hfirst, by simpa only [List.drop_left] using htail⟩
  · rintro ⟨hfirst, htail⟩
    exact ⟨w.drop p.length, (List.prefix_iff_eq_append.mp hfirst.2.1).symm, hfirst, htail⟩

private theorem first_token_unique {rules : List (RegularExpression α × Label)}
    {w p q : List α} {label other : Label} (hp : IsMaximalMunchToken rules w p label)
    (hq : IsMaximalMunchToken rules w q other) : p = q ∧ label = other := by
  obtain ⟨_, hp, i, hi, hmi, hfi, hli⟩ := hp
  obtain ⟨_, hq, j, hj, hmj, hfj, hlj⟩ := hq
  have hlen := Nat.le_antisymm (hlj p i hp hmi) (hli q j hq hmj)
  have heq := (List.prefix_of_prefix_length_le hp hq hlen.le).eq_of_length hlen
  subst q
  have hij := le_antisymm (hfi j hmj) (hfj i hmi)
  subst j
  exact ⟨rfl, hi.symm.trans hj⟩

/-- **Uniqueness of full maximal-munch tokenization.** For any ordered rule list and input,
any two full maximal-munch tokenizations have identical lexemes and labels in order. This
asserts at most one tokenization, not that one always exists; it requires no distinctness
condition on the rules or labels. Source: Egolf, Lasser, and Fisher,
*Verbatim: A Verified Lexer Generator*, §V.B (Uniqueness), for empty unprocessed suffix. -/
theorem maximalMunchTokenization_unique {rules : List (RegularExpression α × Label)}
    {w : List α} {ts us : List (List α × Label)} (ht : IsMaximalMunchTokenization rules w ts)
    (hu : IsMaximalMunchTokenization rules w us) : ts = us := by
  induction ts generalizing w us with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us =>
      obtain ⟨q, label⟩ := u
      have hw := isMaximalMunchTokenization_nil_iff.mp ht
      subst w
      have h := (isMaximalMunchTokenization_cons_iff.mp hu).1
      exact (h.1 (List.eq_nil_of_prefix_nil h.2.1)).elim
  | cons t ts ih =>
    obtain ⟨p, label⟩ := t
    cases us with
    | nil =>
      have hw := isMaximalMunchTokenization_nil_iff.mp hu
      subst w
      have h := (isMaximalMunchTokenization_cons_iff.mp ht).1
      exact (h.1 (List.eq_nil_of_prefix_nil h.2.1)).elim
    | cons u us =>
      obtain ⟨q, other⟩ := u
      obtain ⟨ht, ht'⟩ := isMaximalMunchTokenization_cons_iff.mp ht
      obtain ⟨hu, hu'⟩ := isMaximalMunchTokenization_cons_iff.mp hu
      obtain ⟨rfl, rfl⟩ := first_token_unique ht hu
      exact congrArg ((p, label) :: ·) (ih ht' hu')

end Cslib.Language.Lexing
