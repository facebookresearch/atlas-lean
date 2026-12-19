/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.MorrillBrackets

open Cslib.MorrillBrackets

private abbrev F := Formula Bool
private abbrev a : F := .atom true
private abbrev b : F := .atom false

-- Brackets create a new stoup without moving either of the outer neighbors into it.
example : (Context.surround .hole {a} [.form b] [.form a]).fill ⟨{b}, [.form a]⟩ =
    (⟨{a}, [.form b, .bracket {b} [.form a], .form a]⟩ : Zone Bool) := rfl

-- The old promotion permits an empty stoup and empty sequence, whereas the new rule has
-- exactly one marked formula in the sequence and no stoup.
example : Derivable .older ⟨0, []⟩ (.bang (.unit : F)) := .promoteOlder .unitR
example : Derivable .newer ⟨0, [.form a.bang]⟩ a.bang.bang := .promoteNewer (.ax _)

-- Stoups of the multiplicative premises add, retaining duplicate assumptions.
private theorem stoupAtom (e : Edition) (A : F) : Derivable e ⟨{A}, []⟩ A :=
  Derivable.perm (K := .hole) (s := 0) (l := []) (r := []) (.ax A)

example (e : Edition) : Derivable e ⟨{a} + {a}, []⟩ (.prod a a) :=
  Derivable.prodR (stoupAtom e a) (stoupAtom e a)

-- A nonempty copied stoup and the island disappear in the older rule.
example (K : Context Bool) (l Γ r : List (Tree Bool)) (B : F)
    (h : Derivable .older (K.fill ⟨{a, b}, l ++ .bracket {b} Γ :: r⟩) B) :
    Derivable .older (K.fill ⟨{a, b}, l ++ Γ ++ r⟩) B :=
  Derivable.contractOlder (s := {a}) (t := {b}) (by simp) h

-- In the newer conclusion the island survives with exactly two brackets, both stoups empty.
example (K : Context Bool) (l Γ r : List (Tree Bool)) (B : F)
    (h : Derivable .newer (K.fill ⟨{a}, l ++ .bracket {a} Γ :: r⟩) B) :
    Derivable .newer (K.fill ⟨{a}, l ++ .bracket 0 [.bracket 0 Γ] :: r⟩) B :=
  Derivable.contractNewer (s := 0) (A := a) h

-- Use both copies of the atom, one outside and one inside the island, to prove a product.
private theorem islandProduct (e : Edition) :
    Derivable e ⟨{a}, [.bracket {a} []]⟩ (.prod a a.diamond) := by
  simpa [Zone.wrap] using Derivable.prodR (stoupAtom e a) (Derivable.diamondR (stoupAtom e a))

example : Derivable .older ⟨{a}, []⟩ (.prod a a.diamond) := by
  simpa [Context.fill] using Derivable.contractOlder (K := .hole) (s := 0) (t := {a})
    (l := []) (Γ := []) (r := []) (by simp) (by simpa [Context.fill] using islandProduct .older)

example : Derivable .newer ⟨{a}, [.bracket 0 [.bracket 0 []]]⟩ (.prod a a.diamond) :=
  Derivable.contractNewer (K := .hole) (s := 0) (A := a)
    (l := []) (Γ := []) (r := []) (islandProduct .newer)

-- An outer bracket or a nonempty focused zone cannot vanish when a context is filled.
private theorem fill_empty {K : Context Bool} {z : Zone Bool} (h : K.fill z = ⟨0, []⟩) :
    z = ⟨0, []⟩ := by
  induction K generalizing z with
  | hole => exact h
  | surround K s l r ih =>
    have q := ih h
    simp [Zone.mk.injEq] at q

-- The old empty promotion is not derivable in the newer calculus. Every left rule leaves
-- an assumption, an enclosing bracket, or a nonempty stoup; the new promotion needs `!A`.
private theorem newer_no_closed_bang {e : Edition} {z : Zone Bool} {B : F} (d : Derivable e z B) :
    e = .newer → z = ⟨0, []⟩ → ∀ A, B ≠ .bang A := by
  cases d <;> intro he hz A hA <;> first
    | solve | cases he
    | solve | cases hA
    | solve | simp [Zone.mk.injEq] at hz
    | have hz' := fill_empty hz
      simp [Zone.mk.injEq] at hz'

example : ¬ Derivable .newer ⟨0, []⟩ (.bang (.unit : F)) :=
  fun d ↦ newer_no_closed_bang d rfl rfl _ rfl

-- With an empty antecedent, a last diamond-right rule is impossible (it leaves a bracket).
-- Old contraction cannot erase that bracket: its copied stoup is nonempty and survives outside.
private theorem older_no_closed_diamond {e : Edition} {z : Zone Bool} {B : F}
    (d : Derivable e z B) : e = .older → z = ⟨0, []⟩ → ∀ A, B ≠ .diamond A := by
  have emptyRight {s t : Multiset F} (h : s + t = 0) : t = 0 := by
    have hc := congrArg Multiset.card h
    simpa using (Nat.add_eq_zero_iff.mp (by simpa using hc) : s.card = 0 ∧ t.card = 0).2
  cases d <;> intro he hz A hA <;> first
    | solve | cases he
    | solve | cases hA
    | solve | simp [Zone.mk.injEq] at hz
    | solve
      | have hz' := fill_empty hz
        simp [Zone.mk.injEq] at hz'
    | have hs := congrArg Zone.stoup (fill_empty hz)
      exact absurd (emptyRight hs) (by assumption)

example : ¬ Derivable .older ⟨0, []⟩ (.diamond (.unit : F)) :=
  fun d ↦ older_no_closed_diamond d rfl rfl _ rfl

-- A genuine nested derivation: introduce a diamond, then apply a left division rule
-- inside the bracket rather than moving either formula to the outer zone.
example (e : Edition) :
    Derivable e ⟨0, [.bracket 0 [.form (.over b a), .form a]]⟩ (.diamond b) := by
  apply Derivable.overL (K := .surround .hole 0 [] []) (s := 0) (t := 0)
    (Γ := [.form a]) (l := []) (r := []) (.ax a)
  exact .diamondR (.ax b)
