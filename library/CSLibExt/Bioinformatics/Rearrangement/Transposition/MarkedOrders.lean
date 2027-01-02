/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Witnesses
import Mathlib.Data.List.Sort

/-!
# Relative orders of two or three backward triples

Merge the three marks of each cycle in increasing order. An alternating pair can be handled
directly; otherwise look up the word up to renaming the cycles and check its witness.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges

/-- Interleavings of two lists with bounded recursion depth. -/
def weaveN : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, a, b => [a ++ b]
  | _+1, [], b => [b]
  | _+1, x :: a, [] => [x :: a]
  | n+1, x :: a, y :: b => ((weaveN n a (y :: b)).map (x :: ·)) ++
      ((weaveN n (x :: a) b).map (y :: ·))

/-- All order-preserving interleavings of two lists. -/
def weaves (a b : List ℕ) := weaveN (a.length + b.length) a b

/-- Merging lists by a comparison key yields one of their order-preserving interleavings. -/
lemma merge_is_weave (key : ℕ → ℕ) (a b : List ℕ) :
    (a.merge b fun i j => key i ≤ key j) ∈ weaves a b := by
  suffices h : ∀ n (a b : List ℕ), a.length + b.length ≤ n → (a.merge b fun i j => key i ≤ key j) ∈
      weaveN n a b from h _ a b le_rfl
  intro n
  induction n with
  | zero =>
    rintro a b h
    have : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    simp [weaveN]
  | succ n ih =>
    rintro (_ | ⟨x, a⟩) (_ | ⟨y, b⟩) h <;> simp only [List.length_cons, List.length_nil] at h
    · simp [weaveN]
    · simp [weaveN]
    · simp [weaveN]
    · simp only [weaveN, List.mem_append]
      rw [List.cons_merge_cons]
      split
      · exact .inl (List.mem_map.2 ⟨_, ih a (y :: b) (by simp; omega), rfl⟩)
      · exact .inr (List.mem_map.2 ⟨_, ih (x :: a) b (by simp; omega), rfl⟩)

/-- The possible label orders of two sorted triples. -/
def sixOrders := weaves [0, 1, 2] [3, 4, 5]
/-- The possible label orders of three sorted triples. -/
def nineOrders := sixOrders.flatMap fun ab => weaves ab [6, 7, 8]

-- The mark labels are grouped into descending cycles of length three.
/-- The backward cyclic successor within a group of three consecutive labels. -/
def prev (i : ℕ) : ℕ := 3 * (i / 3) + (i + 2) % 3
/-- Ordered marked state with a backward successor on each group of three. -/
def groupState (k : ℕ) (ord : List ℕ) : State := ⟨ord, (List.range k).map prev⟩
/-- Gap of the first triple containing a mark outside that triple. -/
def localSector (ord : List ℕ) (v : ℕ) : ℕ :=
  let rank := ord.idxOf v
  if ord.idxOf 0 < rank && rank < ord.idxOf 1 then 0
  else if ord.idxOf 1 < rank && rank < ord.idxOf 2 then 1 else 2

/-- Each gap of the first triple is crossed by another group. -/
def needed (k : ℕ) (ord : List ℕ) : Bool := (List.range 3).all fun r =>
  (List.range k).any fun x => 3 ≤ x && localSector ord x == r &&
    (List.range k).any fun y => x / 3 == y / 3 && localSector ord y != r

/-- Three successive labeled cuts. -/
abbrev ThreeCuts := Cut × Cut × Cut

-- If two descending triples alternate, they need no third triple.
/-- The direct three-cut sequence if the marks of two groups alternate. -/
def pairCuts (ord : List ℕ) (i j : ℕ) : Option ThreeCuts :=
  let v := ord.filter fun x => x / 3 == i || x / 3 == j
  match v with
  | [a, b, c, d, e, f] => if a / 3 == c / 3 && c / 3 == e / 3 && b / 3 == d / 3 && d / 3 == f / 3
      then
      some ((a, c, e), (d, b, f), (c, e, a)) else none
  | _ => none

/-- Choose a candidate sequence directly or by relabeling a tabulated witness. -/
def chooseCuts (ord : List ℕ) : Option ThreeCuts :=
  let paired := (pairCuts ord 0 1).orElse fun _ => (pairCuts ord 0 2).orElse fun _ =>
      pairCuts ord 1 2
  paired.orElse fun _ => Id.run do
    let colors := ord.map (· / 3)
    let word := colors.map (colors.eraseDups.idxOf ·)
    let some row := witnesses.find? (fun r => r.1 == word) | return none
    let transport (c : Cut) : Cut := (ord.getD c.1 9, ord.getD c.2.1 9, ord.getD c.2.2 9)
    return some (transport row.2.1, transport row.2.2.1, transport row.2.2.2)

/-- An order is not required, or its selected sequence passes the local check. -/
def passes (k : ℕ) (ord : List ℕ) : Bool := !needed k ord ||
  match chooseCuts ord with
  | some (a, b, c) => checkState (groupState k ord) a b c
  | none => false

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph.MarkedEdges
