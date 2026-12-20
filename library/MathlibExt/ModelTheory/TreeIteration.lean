/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Preorder.Chain

/-!
# Tree iterations of relational structures

A weak tree iteration has finite words as nodes, with prefix, immediate successor, and the
alphabet relations copied to the children of each node. The strong iteration also records when a
word ends with the same letter twice. Either iteration can be expanded by the equal-level relation.
We also define the path, chain, sibling, and level domains used to restrict logical quantifiers.

See Spelten, Thomas, and Winter, [*Trees over Infinite Structures and Path Logics with
Synchronization*](https://arxiv.org/abs/1111.3107v1), §§1–2.
-/

@[expose] public section

namespace TreeIteration

universe u v

variable {α : Type u}

/-- The immediate successor relation on finite words, obtained by appending one letter. -/
def Child (u v : List α) : Prop := ∃ a : α, v = u ++ [a]

/-- Lifting an alphabet relation tests the last letters of words with a common parent. -/
def LiftRelation {n : ℕ} (R : (Fin n → α) → Prop) (words : Fin n → List α) : Prop :=
  ∃ (p : List α) (letters : Fin n → α), (∀ i, words i = p ++ [letters i]) ∧ R letters

/-- The clone predicate holds at words whose last two letters are equal. -/
def Clone (w : List α) : Prop := ∃ (p : List α) (a : α), w = p ++ [a, a]

/-- Two nodes are on the same level if their words have the same length. -/
def EqualLevel (u v : List α) : Prop := u.length = v.length

/-- Any two arguments to a true lifted relation lie on the same level. -/
theorem equalLevel_of_liftRelation {n : ℕ} {R : (Fin n → α) → Prop}
    {words : Fin n → List α} (h : LiftRelation R words) (i j : Fin n) :
    EqualLevel (words i) (words j) := by
  obtain ⟨p, letters, hw, _⟩ := h
  simp [EqualLevel, hw i, hw j]

/-- Symbols of a tree iteration of an alphabet with `R n` the `n`-ary alphabet symbols.
The first Boolean enables the clone predicate; the second enables the equal-level relation. -/
inductive RelationSymbol (R : ℕ → Type v) : Bool → Bool → ℕ → Type v
  | prefixRel {strong sync : Bool} : RelationSymbol R strong sync 2
  | child {strong sync : Bool} : RelationSymbol R strong sync 2
  | alphabet {strong sync : Bool} {n : ℕ} : R n → RelationSymbol R strong sync n
  | clone {sync : Bool} : RelationSymbol R true sync 1
  | equalLevel {strong : Bool} : RelationSymbol R strong true 2

/-- Interpret all symbols of the chosen tree iteration on the type `List α` of finite words. -/
def realize {R : ℕ → Type v} (I : ∀ {n : ℕ}, R n → (Fin n → α) → Prop) :
    ∀ {strong sync : Bool} {n : ℕ}, RelationSymbol R strong sync n → (Fin n → List α) → Prop
  | _, _, _, .prefixRel, w => List.IsPrefix (w 0) (w 1)
  | _, _, _, .child, w => Child (w 0) (w 1)
  | _, _, _, .alphabet r, w => LiftRelation (I r) w
  | _, _, _, .clone, w => Clone (w 0)
  | _, _, _, .equalLevel, w => EqualLevel (w 0) (w 1)

/-- A path is a maximal chain for the prefix relation. -/
abbrev IsPath (P : Set (List α)) : Prop := IsMaxChain List.IsPrefix P

/-- The admissible sets for monadic quantification in chain logic are subsets of paths. -/
def IsChainSet (S : Set (List α)) : Prop := ∃ P : Set (List α), IsPath P ∧ S ⊆ P

/-- The sibling domain associated with a parent is the set of its immediate children. -/
def children (p : List α) : Set (List α) := {w | Child p w}

/-- The nodes at depth `n`, used as the domain for sets quantified on a single level. -/
def level (n : ℕ) : Set (List α) := {w | w.length = n}

end TreeIteration
