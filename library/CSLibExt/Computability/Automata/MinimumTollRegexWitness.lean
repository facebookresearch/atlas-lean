/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # A cheapest matching word for a regular expression -/

@[expose] public section
namespace RegexToll

/-- **Charge the sum of the nonnegative letter tolls in a word.**
The empty word has cost zero, even when some nonempty words also cost zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
regular expressions and structural induction, pp. 3–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture does not
treat letter tolls; this additive objective is defined here. -/
def charge {A : Type*} (c : A → Nat) (w : List A) := (w.map c).sum

/-- **Select a cheapest witness bottom-up, preferring the left union branch on a tie.**
Concatenation requires both witnesses; a star returns the empty word without a witness from its
body. `RegexToll.minimum` shows that `none` is returned exactly for the empty language, and that
the empty word, returned for every star, has least toll.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
regular expressions and structural induction, pp. 3–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source's
structural witness argument is refined here to a cost minimization. -/
def best {A : Type*} (c : A → Nat) : RegularExpression A → Option (List A)
  | .zero => none | .epsilon => some [] | .char a => some [a] | .star _ => some []
  | .plus r s => match best c r,best c s with
    | none,y => y | x,none => x | some x,some y => some (if charge c x ≤ charge c y then x else y)
  | .comp r s => do return (←best c r)++(←best c s)

/-- **The returned word belongs to the language and minimizes toll among all its words.**
For a native regular expression, a missing answer occurs exactly when no word matches.
A successful answer is an actual witness attaining the global least toll, not just a
lower bound. The theorem does not claim that the least-toll word is unique.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
regular expressions and structural induction, pp. 3–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Lemma 2.4 and its proof
build a matching word of each ∅-free expression by these structural cases; the lecture does not
treat letter tolls or least-toll words. -/
theorem minimum {A : Type*} (c : A → Nat) (r : RegularExpression A) :
    (best c r=none ↔ ∀ v, v ∉ r.matches') ∧
    ∀ w, best c r=some w → w ∈ r.matches' ∧ ∀ v ∈ r.matches', charge c w ≤ charge c v := by
  have spec (e : RegularExpression A) : match best c e with
      | none => ∀ v, v ∉ e.matches'
      | some w => w ∈ e.matches' ∧ ∀ v ∈ e.matches', charge c w ≤ charge c v := by
    induction e with
    | zero => simp [best]
    | epsilon => simp [best,charge]
    | char a => change [a] ∈ ({[a]} : Set _) ∧ _; exact ⟨rfl,fun v hv => by cases hv; rfl⟩
    | star e ih => simp [best,charge,Language.nil_mem_kstar]
    | plus l r il ir =>
      cases a : best c l <;> cases b : best c r <;> simp [a,b] at il ir <;>
        simp only [best,a,b,RegularExpression.matches',Language.mem_add]
          <;> (try split) <;> grind
    | comp l r il ir =>
      cases a : best c l <;> cases b : best c r <;> simp [a,b] at il ir <;>
        simp [best,a,b,Language.mem_mul,charge,List.sum_append] <;> grind [charge]
  have sr := spec r; cases e : best c r with
  | none => simp_all
  | some w =>
    simp only [e] at sr
    constructor
    · exact ⟨by simp,fun h => False.elim (h w sr.1)⟩
    · rintro v hv; cases hv; exact sr

end RegexToll
