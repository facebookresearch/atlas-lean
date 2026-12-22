/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ZFVonNeumannOrdinal
import Mathlib.ModelTheory.Bundled
import Mathlib.Order.Basic

/-! # Regression tests for the first-order von Neumann ordinal formula -/

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

local notation:50 x:51 " ∈ₛ " y:51 => Structure.RelMap Language.adj ![x, y]

section NaturalNumbers

-- Read `m ∈ n` as `m < n`, so that each natural number is the set of the smaller ones.
local instance : Language.graph.Structure ℕ where
  RelMap | .adj => fun v ↦ v 0 < v 1

private theorem nat_mem_iff (m n : ℕ) : (m ∈ₛ n) ↔ m < n := Iff.rfl

-- Every natural number satisfies the formula, so it is not vacuous.
example (n : ℕ) : isVonNeumannOrdinal.Realize ![n] := by
  rw [realize_isVonNeumannOrdinal]
  simp only [nat_mem_iff, Matrix.cons_val_zero]
  refine ⟨fun y hy z hz ↦ hz.trans hy, fun y _ ↦ lt_irrefl y,
    fun y z w _ _ _ hyz hzw ↦ hyz.trans hzw, fun y z _ _ ↦ lt_trichotomy y z,
    fun s _ ⟨t, ht⟩ ↦ ⟨0, Nat.zero_lt_of_lt ht, fun u _ ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos u with hu | hu
  · exact Or.inr hu.symm
  · exact Or.inl hu

end NaturalNumbers

section Integers

-- Read `m ∈ n` as `m < n` on the integers: membership is a strict linear order on the members
-- of every element, but the element itself has no least member.
local instance : Language.graph.Structure ℤ where
  RelMap | .adj => fun v ↦ v 0 < v 1

private theorem int_mem_iff (m n : ℤ) : (m ∈ₛ n) ↔ m < n := Iff.rfl

-- The least-member clause fails: the members of `n` have no least one.
example (n : ℤ) : ¬ isVonNeumannOrdinal.Realize ![n] := by
  rw [realize_isVonNeumannOrdinal]
  simp only [int_mem_iff, Matrix.cons_val_zero]
  rintro ⟨-, -, -, -, hleast⟩
  obtain ⟨m, hm, hmin⟩ := hleast n (fun _ ht ↦ ht) ⟨n - 1, by omega⟩
  rcases hmin (m - 1) (by omega) with h | h <;> omega

end Integers

section Loop

-- A single element that is a member of itself.
local instance : Language.graph.Structure Unit where
  RelMap | .adj => fun _ ↦ True

-- Irreflexivity fails, so the element is not a von Neumann ordinal.
example : ¬ isVonNeumannOrdinal.Realize ![()] := by
  rw [realize_isVonNeumannOrdinal]
  rintro ⟨-, hirr, -⟩
  exact hirr () trivial trivial

end Loop

-- Client: by soundness, in every model of `ZFTheory` an element satisfying the formula is not a
-- member of itself.
example (N : ZFTheory.ModelType.{0, 0, 0}) (x : N) (hx : isVonNeumannOrdinal.Realize ![x]) :
    ¬ x ∈ₛ x := by
  have h := zfTheory_provable_ordinal_not_mem_self.models N (fun _ ↦ x) default
  change Formula.Realize _ _ at h
  rw [Formula.realize_relabel, Subsingleton.elim ((fun _ ↦ x) ∘ Empty.elim) default] at h
  simp only [Formula.Realize] at h
  have hx' := h x
  rw [Formula.realize_relabel_sumInr, Formula.realize_imp, Formula.realize_not,
    Formula.realize_rel₂] at hx'
  exact hx' ((realize_isVonNeumannOrdinal _).mpr ((realize_isVonNeumannOrdinal ![x]).mp hx))

end Cslib.Logic.FOL
