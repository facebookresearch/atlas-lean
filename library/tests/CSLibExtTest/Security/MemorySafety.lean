/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.MemorySafety

/-!
# Tests of block-based memory and command evaluation
-/

namespace Cslib.Security.MemorySafety.Tests

-- Block 3 has no cell at its base. Block 6 occurs only in a heap value.
private def sparse : State ℕ ℕ :=
  ⟨Finmap.singleton 0 (.ptr 3 0), Finmap.singleton (3, -1) (.ptr 6 9)⟩

private def cell : Expr ℕ := .bin .sub (.var 0) (.int 1)

example : Expr.eval sparse (.var 1) = .nil := by decide
example : Expr.eval sparse (.bin .eq .nil (.int 0)) = .bool false := by decide
example : Expr.eval sparse (.bin .eq cell (.var 0)) = .bool false := by decide
example : BinOp.eval .eq (.ptr 1 0 : Value ℕ) (.ptr 2 0) = .bool false := by decide
example : Expr.eval sparse (.bin .add (.int 1) cell) = .ptr 3 0 := by decide
example : Expr.eval sparse (.offset (.bin .add cell (.int 3))) = .int 2 := by decide
example : Expr.eval sparse (.bin .sub (.int 1) cell) = .nil := by decide
example : Expr.eval sparse (.bin .le cell cell) = .nil := by decide
example : Expr.eval sparse (.bin .and (.bool false) .nil) = .nil := by decide

example : sparse.vars = {0} ∧ Disjoint sparse.blocks ({6} : Finset ℕ) := by decide
example : sparse.blocks = {3} ∧ sparse.ids = {3, 6} := by decide
example : (sparse.eraseBlock 3).ids = {3} := by decide
example : sparse.fresh.val ∉ ({3, 6} : Finset ℕ) := by
  rw [← (show sparse.ids = {3, 6} by decide)]
  exact sparse.fresh.property

example (π : Equiv.Perm ℕ) :
    (sparse.rename π).locals.lookup 0 = some (.ptr (π 3) 0) ∧
    (sparse.rename π).heap.lookup (π 3, -1) = some (.ptr (π 6) 9) := by
  simp only [State.rename, Finmap.keysLookupEquiv_symm_apply_lookup]
  rw [π.symm_apply_apply]
  exact ⟨rfl, rfl⟩

example (t : State ℕ ℕ) :
    (sparse ∪ t).locals.lookup 0 = some (.ptr 3 0) ∧
    (sparse ∪ t).heap.lookup (3, -1) = some (.ptr 6 9) := by
  change (sparse.locals ∪ t.locals).lookup 0 = _ ∧ (sparse.heap ∪ t.heap).lookup (3, -1) = _
  rw [Finmap.lookup_union_left (by decide), Finmap.lookup_union_left (by decide)]
  constructor <;> exact Finmap.lookup_singleton_eq

example : (Cmd.ite (.var 2) (.load 1 cell) (.alloc 3 (.var 4))).vars =
    ({0, 1, 2, 3, 4} : Finset ℕ) := by decide

-- The base pointer cannot be dereferenced, but it can release the whole sparse block.
example : Cmd.denote (.load 1 (.var 0)) sparse = Part.some .error := rfl
example : Cmd.denote (.store (.var 0) .nil) sparse = Part.some .error := rfl
example : Cmd.denote (.free cell) sparse = Part.some .error := rfl
example : Cmd.denote (.free (.var 0)) sparse = Part.some (.ok (sparse.eraseBlock 3)) := rfl
example : Cmd.denote (.free (.var 0)) (sparse.eraseBlock 3) = Part.some .error := rfl
example : Cmd.denote (.seq (.store cell (.int 8)) (.load 1 cell)) sparse =
    Part.some (.ok ⟨sparse.locals.insert 1 (.int 8), sparse.heap.insert (3, -1) (.int 8)⟩) := by
  simp [Cmd.denote, Expr.eval, cell, sparse, Finmap.lookup_singleton_eq, BinOp.eval,
    Finmap.mem_singleton]

example (s : State ℕ ℕ) : Cmd.denote (.alloc 0 .nil) s = Part.some .error := rfl
example (s : State ℕ ℕ) : Cmd.denote (.load 0 (.int 0)) s = Part.some .error := rfl
example (s : State ℕ ℕ) : Cmd.denote (.store .nil .nil) s = Part.some .error := rfl
example (s : State ℕ ℕ) : Cmd.denote (.ite (.int 1) .skip .skip) s = Part.some .error := rfl

-- No equality assumptions on variable or block types are needed to use the semantics.
example {X I : Type*} [Denumerable I] (s : State X I) (x : X) :
    letI := Classical.typeDecidableEq X
    letI := Classical.typeDecidableEq I
    Cmd.denote (.alloc x (.int 0)) s = Part.some (.ok (s.allocate x 0)) := rfl

example (s : State ℕ ℕ) (n : ℤ) :
    (s.allocate 0 n).heap.lookup (s.fresh.val, n) = s.heap.lookup (s.fresh.val, n) := by
  unfold State.allocate
  dsimp only
  rw [Finmap.lookup_union_right]
  rw [← Finmap.mem_keys, Finmap.keysLookupEquiv_symm_apply_keys, Finset.mem_product]
  simp

example (s : State ℕ ℕ) (n k : ℤ) (hk : 0 ≤ k) (hkn : k < n) :
    (s.allocate 0 n).heap.lookup (s.fresh.val, k) = some (.int 0) := by
  unfold State.allocate
  dsimp only
  rw [Finmap.lookup_union_left]
  · simp [hk, hkn]
  · rw [← Finmap.mem_keys, Finmap.keysLookupEquiv_symm_apply_keys, Finset.mem_product]
    simp [hk, hkn]

example (s : State ℕ ℕ) : (s.allocate 0 (-1)).heap = s.heap ∧
    (s.allocate 0 (-1)).locals.lookup 0 = some (.ptr s.fresh.val 0) := by
  constructor
  · apply Finmap.ext_lookup
    intro p
    unfold State.allocate
    dsimp only
    rw [Finmap.lookup_union_right]
    rw [← Finmap.mem_keys, Finmap.keysLookupEquiv_symm_apply_keys, Finset.mem_product]
    simp
  · exact Finmap.lookup_insert _

example (s : State ℕ ℕ) :
    Cmd.denote (.while (.bool false) (.free .nil)) s = Part.some (.ok s) := by
  rw [Cmd.denote, Part.eq_some_iff]
  exact PFun.fix_stop (Part.mem_some _)

example (s : State ℕ ℕ) : Cmd.denote (.while .nil .skip) s = Part.some .error := by
  rw [Cmd.denote, Part.eq_some_iff]
  exact PFun.fix_stop (Part.mem_some _)

-- A loop that changes its own guard must retest it in the updated state.
example : Cmd.denote (.while (.var 0) (.assign 0 (.bool false)))
    (⟨Finmap.singleton 0 (.bool true), ∅⟩ : State ℕ ℕ) =
      Part.some (.ok ⟨Finmap.singleton 0 (.bool false), ∅⟩) := by
  rw [Cmd.denote, Part.eq_some_iff]
  apply PFun.mem_fix_iff.mpr
  right
  refine ⟨⟨Finmap.singleton 0 (.bool false), ∅⟩, ?_, PFun.fix_stop ?_⟩
  · simp [Expr.eval, Finmap.lookup_singleton_eq, Cmd.denote, Finmap.insert_singleton_eq]
  · simp [Expr.eval, Finmap.lookup_singleton_eq]

example (s : State ℕ ℕ) : Cmd.denote (.while (.bool true) .skip) s = ⊥ := by
  rw [Cmd.denote]
  apply Part.eq_none_iff.mpr
  intro o ho
  exact PFun.fixInduction' (C := fun _ => False) ho
    (fun t ht => by simp [Expr.eval, Cmd.denote] at ht) (fun _ _ _ _ h => h)

end Cslib.Security.MemorySafety.Tests
