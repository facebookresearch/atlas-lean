/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.DataStructures.FrontYardBackYard
import CSLibExt.Algorithms.Lean.DataStructures.FrontYardBackYardSizing

/-!
# Tests for front-yard and back-yard hash tables

Client examples on a table with two bins of capacity one, keys hashed by parity: a key goes to
its bin while the bin has room and to the back yard afterwards, queries find keys in both
places, re-inserting a stored key changes nothing, and the back yard is unmanaged, so a
deletion that frees a bin leaves the back yard as it was while a later key uses the free bin.
Further examples use the public lemmas, the sizing predicate and the Iceberg capacity of the
sizing module. The `decide` examples evaluate the definitions, so this file imports the table
module with `import all`; the lemma examples need only its public lemmas.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FrontYardBackYardTests

open Cslib.Algorithms.Lean.FrontYardBackYard

private def hp : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private def t0 : Table ℕ := Table.empty 2 1 hp

-- Key 0 fills bin 0; key 2 also hashes to bin 0 and goes to the back yard.
example : 0 ∈ (t0.insert 0).frontYard ⟨0, by decide⟩ := by decide
example : 2 ∈ ((t0.insert 0).insert 2).backYard := by decide
example : 2 ∉ ((t0.insert 0).insert 2).frontYard ⟨0, by decide⟩ := by decide

-- Queries find keys in a bin and in the back yard; key 1 goes to bin 1.
example : ((t0.insert 0).insert 2).Mem 0 ∧ ((t0.insert 0).insert 2).Mem 2 := by decide
example : ¬ ((t0.insert 0).insert 2).Mem 1 := by decide
example : 1 ∈ (((t0.insert 0).insert 2).insert 1).frontYard ⟨1, by decide⟩ := by decide

-- Re-inserting a stored key changes nothing.
example : ((t0.insert 0).insert 0).backYard = ∅ := by decide

-- Deleting 0 empties bin 0, but key 2 stays in the back yard (an unmanaged back yard).
example : (((t0.insert 0).insert 2).erase 0).frontYard ⟨0, by decide⟩ = ∅ := by decide
example : 2 ∈ (((t0.insert 0).insert 2).erase 0).backYard := by decide
example : ¬ (((t0.insert 0).insert 2).erase 0).Mem 0 := by decide

-- A key inserted after that deletion uses the free bin.
example : 4 ∈ ((((t0.insert 0).insert 2).erase 0).insert 4).frontYard ⟨0, by decide⟩ := by
  decide

-- The public lemmas: queries after insertion and deletion, the back yard after an insertion.
example (T : Table ℕ) (x : ℕ) : (T.insert x).Mem x := (T.mem_insert_iff x x).2 (Or.inl rfl)
example (T : Table ℕ) (x : ℕ) : ¬ (T.erase x).Mem x := fun h => ((T.mem_erase_iff x x).1 h).1 rfl
example (T : Table ℕ) (x : ℕ) (hx : ¬ T.Mem x)
    (hfull : ¬ (T.frontYard (T.hash x)).card < T.binCapacity) :
    (T.insert x).backYard = insert x T.backYard := by
  rw [Table.backYard_insert, ite_eq_right (not_or.2 ⟨hx, hfull⟩)]
example (x : ℕ) : ¬ t0.Mem x := Table.not_mem_empty 2 1 hp x

-- The shape lemmas: bins, capacity and the bin of each key through empty, insert and erase.
example : (Table.empty 2 1 hp).numBins = 2 := Table.numBins_empty 2 1 hp
example (T : Table ℕ) (x : ℕ) :
    ((T.insert x).erase x).binCapacity = T.binCapacity := by
  rw [Table.binCapacity_erase, Table.binCapacity_insert]
example (T : Table ℕ) (x y : ℕ) : (((T.insert x).erase x).hash y : ℕ) = T.hash y := by
  rw [Table.val_hash_erase, Table.val_hash_insert]
example (x : ℕ) : ((Table.empty 2 1 hp).hash x : ℕ) = x % 2 := Table.val_hash_empty 2 1 hp x

-- Two bins of capacity three suit four keys with mean load two.
example : (Table.empty 2 3 hp).IsSizedFor 4 2 :=
  (Table.isSizedFor_iff _ _ _).2 ⟨Table.numBins_empty 2 3 hp, by
    rw [Table.binCapacity_empty]; decide⟩

-- With the constant `k = 0` the Iceberg threshold vanishes and the capacity is `h`.
example (h : ℝ) : icebergThreshold 0 h = 0 := by
  simp [icebergThreshold_eq]
example : icebergBinCapacity 0 5 = 5 := by
  simp [icebergBinCapacity_eq, icebergThreshold_eq]

end Cslib.Algorithms.Lean.FrontYardBackYardTests
