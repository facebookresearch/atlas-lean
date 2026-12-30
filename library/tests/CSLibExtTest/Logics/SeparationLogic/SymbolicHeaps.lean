/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.SeparationLogic.SymbolicHeaps

/-!
# Tests for symbolic heaps with list segments

1. With the stack mapping $x$ to the l-value $1$ and $y$ to $\mathit{nil}$, and the heap with one
   cell at $1$ holding $\mathit{nil}$, the state satisfies $x \mapsto y$, $\mathrm{ls}(x, y)$ and
   the symbolic heap $x \ne y \mid x \mapsto y$.
2. The end of a list segment is dangling: if $\mathrm{ls}^n(a, b)$ holds in $h$ and $b$ is an
   l-value, then $b$ is not allocated in $h$.
3. $\mathrm{ls}(x, x)$ holds exactly in the empty heap.
4. The entailment $x \ne y \mid x \mapsto y \vdash \mathrm{ls}(x, y)$ is valid.
-/

@[expose] public section

namespace Cslib.Logic.SeparationLogic.SymbolicHeapsTests

open Cslib.Logic.SeparationLogic.SymbolicHeaps

/-- The stack mapping the variable `0` to the l-value `1` and the variable `1` to `nil`. -/
abbrev s₁ : Stack (Fin 2) ℕ := fun i => if i = 0 then some 1 else none

/-- The heap with one cell, at the l-value `1`, holding `nil`. -/
abbrev h₁ : Heap ℕ := Finmap.singleton 1 none

-- 1. The state satisfies `x ↦ y`.
example : SpatialAtom.Holds s₁ h₁ (.pointsTo (.var 0) (.var 1)) := ⟨1, rfl, rfl⟩

-- 1. The state satisfies `ls(x, y)`, through `ls¹`.
example : SpatialAtom.Holds s₁ h₁ (.ls (.var 0) (.var 1)) :=
  ⟨1, by simp [Expr.eval, s₁], none, h₁, ∅, Finmap.Disjoint.symm _ _ (Finmap.disjoint_empty _),
    Finmap.union_empty.symm, ⟨1, rfl, rfl⟩, rfl, rfl⟩

-- 1. The state satisfies the symbolic heap `x ≠ y | x ↦ y`.
example : SymbolicHeap.Satisfies s₁ h₁ ⟨[.ne (.var 0) (.var 1)], [.pointsTo (.var 0) (.var 1)]⟩ :=
  ⟨fun π hπ => by
      rw [List.mem_singleton] at hπ
      subst hπ
      simp [PureAtom.Holds, Expr.eval, s₁],
    h₁, ∅, Finmap.Disjoint.symm _ _ (Finmap.disjoint_empty _), Finmap.union_empty.symm,
    ⟨1, rfl, rfl⟩, rfl⟩

-- 2. The end of a list segment is dangling.
example {L : Type*} [DecidableEq L] :
    ∀ (n : ℕ) (a b : Option L) (h : Heap L) (l : L), lsN n a b h → b = some l → l ∉ h := by
  intro n
  induction n with
  | zero =>
    rintro a b h l ⟨-, rfl⟩ -
    exact Finmap.notMem_empty
  | succ n ih =>
    rintro a b h l ⟨hab, v, g₁, g₂, -, rfl, ⟨l₁, rfl, rfl⟩, hrest⟩ hb
    rw [Finmap.mem_union, Finmap.mem_singleton, not_or]
    exact ⟨fun hl => hab (by rw [hb, hl]), ih v b g₂ l hrest hb⟩

-- 3. `ls(x, x)` holds exactly in the empty heap.
example {L : Type*} [DecidableEq L] (s : Stack (Fin 2) L) (h : Heap L) :
    SpatialAtom.Holds s h (.ls (.var 0) (.var 0)) ↔ h = ∅ := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact hn.2
    | succ n => exact absurd rfl hn.1
  · intro hh
    exact ⟨0, rfl, hh⟩

-- 4. The entailment `x ≠ y | x ↦ y ⊢ ls(x, y)` is valid.
example {L : Type*} [DecidableEq L] :
    SymbolicHeap.EntailmentValid L
      ⟨[.ne (.var (0 : Fin 2)) (.var 1)], [.pointsTo (.var 0) (.var 1)]⟩
      ⟨[], [.ls (.var 0) (.var 1)]⟩ := by
  rintro s h ⟨hpure, g₁, g₂, hd, rfl, ⟨l, hl, rfl⟩, rfl⟩
  have hne : (Expr.var (0 : Fin 2)).eval s ≠ (Expr.var 1).eval s :=
    hpure (.ne (.var 0) (.var 1)) (List.mem_singleton_self _)
  refine ⟨by simp, Finmap.singleton l ((Expr.var (1 : Fin 2)).eval s) ∪ ∅, ∅,
    Finmap.Disjoint.symm _ _ (Finmap.disjoint_empty _), Finmap.union_empty.symm, ⟨1, hne, ?_⟩,
    rfl⟩
  exact ⟨(Expr.var (1 : Fin 2)).eval s, Finmap.singleton l ((Expr.var (1 : Fin 2)).eval s), ∅,
    Finmap.Disjoint.symm _ _ (Finmap.disjoint_empty _), rfl, ⟨l, hl, rfl⟩, rfl, rfl⟩

end Cslib.Logic.SeparationLogic.SymbolicHeapsTests
