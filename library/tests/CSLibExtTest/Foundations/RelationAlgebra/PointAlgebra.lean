/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.RelationAlgebra.PointAlgebra

open Cslib Cslib.RelationAlgebra

private abbrev PA := ComplexAlgebra pointAlgebra.val

-- Identity set and converse function match the specification.
example : pointAlgebra.val.id = {.eq} := pointAlgebra.property.1
example : pointAlgebra.val.conv = Ordering.swap := pointAlgebra.property.2.1

-- The complex algebra of the point algebra is an integral complete atomic relation algebra.
example : IsIntegral PA := (ComplexAlgebra.isIntegral_iff _).mpr ⟨.eq, pointAlgebra.property.1⟩
example : RelationAlgebra PA := inferInstance

-- Converse fixes `.eq` and swaps `.lt` and `.gt`.
example : star (⟨{.eq}⟩ : PA) = ⟨{.eq}⟩ := by
  ext a; cases a <;> simp [pointAlgebra.property.2.1]
example : star (⟨{.lt}⟩ : PA) = ⟨{.gt}⟩ := by
  ext a; cases a <;> simp [pointAlgebra.property.2.1]
example : star (⟨{.gt}⟩ : PA) = ⟨{.lt}⟩ := by
  ext a; cases a <;> simp [pointAlgebra.property.2.1]

-- Composition table on singletons via the specified subset-multiplication formula.
example : (⟨{.eq}⟩ * ⟨{.eq}⟩ : PA) = ⟨{.eq}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.eq}⟩ * ⟨{.lt}⟩ : PA) = ⟨{.lt}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.eq}⟩ * ⟨{.gt}⟩ : PA) = ⟨{.gt}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.lt}⟩ * ⟨{.eq}⟩ : PA) = ⟨{.lt}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.gt}⟩ * ⟨{.eq}⟩ : PA) = ⟨{.gt}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.lt}⟩ * ⟨{.lt}⟩ : PA) = ⟨{.lt}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.gt}⟩ * ⟨{.gt}⟩ : PA) = ⟨{.gt}⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.lt}⟩ * ⟨{.gt}⟩ : PA) = ⟨Set.univ⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
example : (⟨{.gt}⟩ * ⟨{.lt}⟩ : PA) = ⟨Set.univ⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]

-- The only cycle beginning with (`.gt`, `.gt`) is (`.gt`, `.gt`, `.gt`).
example (t : Ordering) : (.gt, .gt, t) ∈ pointAlgebra.val.cycles ↔ t = .gt := by
  cases t <;> simp [pointAlgebra]

-- The subset product matches union of singleton products for a mixed subset.
example : (⟨{.lt, .gt}⟩ * ⟨{.gt}⟩ : PA) = ⟨Set.univ⟩ := by
  ext a; cases a <;> simp [← ComplexAlgebra.mem_carrier, pointAlgebra.property.2.2]
