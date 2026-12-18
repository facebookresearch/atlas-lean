/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

/-!
# d-ary cuckoo hashing

The hashing graph of a `d`-ary cuckoo hash table, slot assignments and the slot-array
representation of a key set, and the candidate scan used by query and deletion, with its
examination count and unit-cost charges.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.DAryCuckooHashing

/-- The hashing graph of keys `X` and slots `Y` under hash functions `h`: its vertices are disjoint
copies of the keys `X` and the slots `Y`; a key `x` is adjacent to a slot `y` exactly when some
hash sends `x` to `y`; and there are no edges between two keys or between two slots. Repeated
hash choices give a single edge. -/
def hashingGraph {U Y : Type*} (X : Finset U) {d : ℕ} (h : Fin d → U → Y) :
    SimpleGraph (↥X ⊕ Y) where
  Adj
    | .inl x, .inr y => ∃ i, h i x = y
    | .inr y, .inl x => ∃ i, h i x = y
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') <;> simp⟩
  loopless := ⟨by rintro (x | y) <;> simp⟩

/-- An assignment chooses a candidate slot for each key without slot collisions. -/
def IsAssignment {U Y : Type*} (X : Finset U) {d : ℕ} (h : Fin d → U → Y)
    (a : ↥X → Y) : Prop :=
  Function.Injective a ∧ ∀ x : ↥X, ∃ i, h i x = a x

/-- A slot array contains exactly the keys at the locations specified by an assignment. -/
def Represents {U Y : Type*} (X : Finset U) (a : ↥X → Y) (slots : Y → Option U) : Prop :=
  ∀ y k, slots y = some k ↔ ∃ x : ↥X, (x : U) = k ∧ a x = y

/-- Scan candidate slots, returning the first hit and the number of slot examinations. -/
def scan {U Y : Type*} [DecidableEq U] (slots : Y → Option U) (k : U) :
    List Y → Option Y × ℕ
  | [] => (none, 0)
  | y :: ys =>
      if slots y = some k then (some y, 1)
      else
        let result := scan slots k ys
        (result.1, result.2 + 1)

/-- Evaluate all hash choices and then scan their slots. -/
def query {U Y : Type*} [DecidableEq U] {d : ℕ} (h : Fin d → U → Y)
    (slots : Y → Option U) (k : U) : Option Y × ℕ :=
  scan slots k (List.ofFn fun i => h i k)

/-- Query, then clear the found slot. Charge one per hash, two per examination and one per write. -/
def delete {U Y : Type*} [DecidableEq U] [DecidableEq Y] {d : ℕ}
    (h : Fin d → U → Y) (slots : Y → Option U) (k : U) :
    (Y → Option U) × ℕ :=
  let result := query h slots k
  match result.1 with
  | none => (slots, d + 2 * result.2)
  | some y => (Function.update slots y none, d + 2 * result.2 + 1)

end Cslib.Algorithms.Lean.DAryCuckooHashing
