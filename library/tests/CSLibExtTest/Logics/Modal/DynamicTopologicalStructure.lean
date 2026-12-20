/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.DynamicTopologicalStructure
import Mathlib.Topology.Order

/-! # Tests for dynamic topological structures -/

namespace CSLibExtTest.Logics.Modal.DynamicTopologicalStructure

open Cslib.Modal
open scoped Topology

/-- The identity map of a topological space, with its topology. -/
def identityStructure (T : Type) [TopologicalSpace T] : DynamicTopologicalStructure T where
  topology := inferInstance
  map := id
  continuous_map := continuous_id

-- The identity map is a homeomorphism.
example (T : Type) [TopologicalSpace T] : (identityStructure T).HasHomeomorphism :=
  ⟨Homeomorph.refl T, rfl⟩

/-- A constant map on the discrete two-point space. -/
def constantStructure : DynamicTopologicalStructure Bool where
  topology := ⊥
  map := fun _ => false
  continuous_map := continuous_const

-- A continuous map that is not injective is not a homeomorphism.
example : ¬ constantStructure.HasHomeomorphism := by
  rintro ⟨e, he⟩
  have h : e true = e false := by
    rw [he]
    rfl
  exact Bool.true_eq_false_eq_False (e.injective h)

-- The continuity field is a real constraint: on the Sierpiński space `Prop`, whose only
-- nontrivial open set is `{True}`, negation is not continuous, so it gives no structure.
example : ¬ Continuous Not := by
  intro h
  have hopen : IsOpen {p : Prop | ¬ p} := continuous_Prop.mp h
  have hmem : {p : Prop | ¬ p} ∈ 𝓝 False := hopen.mem_nhds not_false
  rw [nhds_false, Filter.mem_top] at hmem
  have htrue : True ∈ {p : Prop | ¬ p} := hmem ▸ Set.mem_univ True
  exact htrue trivial

end CSLibExtTest.Logics.Modal.DynamicTopologicalStructure
