/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactness.WeakHausdorffCollapse
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Tests of weak Hausdorffness under closed collapse
-/

open Set Topology

-- Collapse an entire closed line in the plane, not merely a compact subset.
noncomputable example : let key (p : ℝ × ℝ) := if p.2 = 0 then none else some p
    WeakHausdorffSpace (Quotient (Setoid.ker key)) := by
  classical
  intro key
  apply (isQuotientMap_quotient_mk' (s := Setoid.ker key)).weakHausdorffSpace_of_collapse
    (A := {p : ℝ × ℝ | p.2 = 0}) (isClosed_eq continuous_snd continuous_const)
  intro p q
  change Quotient.mk (Setoid.ker key) p = Quotient.mk _ q ↔ _
  rw [Quotient.eq]
  change key p = key q ↔ p = q ∨ p.2 = 0 ∧ q.2 = 0
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0 <;> simp_all [key] <;> rintro rfl <;> contradiction
