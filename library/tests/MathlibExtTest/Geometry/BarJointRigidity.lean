/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.BarJointRigidity

/-!
# Tests for maximal equilibrium stresses
-/

open MathlibExt.Geometry.Rigidity MathlibExt.Geometry.BarJointRigidityWanted

-- At the smallest allowed order on the line, the complete graph has a rank-one stress.
example (p : Fin 3 → EuclideanSpace ℝ (Fin 1)) (hp : IsGenericConfiguration p) :
    ∃ ω, IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) p ω ∧ (stressMatrix ω).rank = 1 := by
  apply (isGenericallyGloballyRigid_iff_exists_stress ⊤ (by decide : 1 ≤ 1)
    (by decide : 1 + 2 ≤ Fintype.card (Fin 3))).2.mp _ p hp
  exact fun q _ ↦ isGloballyRigid_top q

-- A witness at just one generic point supplies a stress at every other generic point.
example (G : SimpleGraph (Fin 4)) (p q : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hp : IsGenericConfiguration p) (hq : IsGenericConfiguration q)
    (ω : Fin 4 → Fin 4 → ℝ) (hω : IsEquilibriumStress G p ω) (hr : (stressMatrix ω).rank = 1) :
    ∃ w, IsEquilibriumStress G q w ∧ (stressMatrix w).rank = 1 := by
  have h := isGenericallyGloballyRigid_iff_exists_stress G (by decide : 1 ≤ 2) (by decide)
  exact h.2.mp (h.1.mpr ⟨p, hp, ω, hω, hr⟩) q hq
