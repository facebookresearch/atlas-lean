/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.NumberTheory.Padics.ProperSpace
public import MathlibExt.Topology.Algebra.ProperAction.PuncturedSpace

@[expose] public section

open Metric

namespace MathlibExtTest.Topology.Algebra.ProperAction.PuncturedSpace

/-! ### Properness of the scalar action -/

-- `ℝˣ` acts properly on `ℝ³ ∖ {0}`, so its orbit space is Hausdorff.
example : ProperSMul ℝˣ {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} := inferInstance

example : T2Space (MulAction.orbitRel.Quotient ℝˣ {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}) :=
  inferInstance

-- The same for `ℂˣ` acting on `ℂ² ∖ {0}`.
example : ProperSMul ℂˣ {x : EuclideanSpace ℂ (Fin 2) // x ≠ 0} := inferInstance

-- Any proper normed field works, for instance the `p`-adic numbers.
example (p : ℕ) [Fact p.Prime] : ProperSMul ℚ_[p]ˣ {x : Fin 2 → ℚ_[p] // x ≠ 0} := inferInstance

-- The action is still proper in infinite dimension, here on the space `ℓ²` of square-summable
-- sequences.
example : ProperSMul ℝˣ {x : lp (fun _ : ℕ => ℝ) 2 // x ≠ 0} := inferInstance

-- The orbit relation is the setoid defining the projective space.
example : projectivizationSetoid ℝ (EuclideanSpace ℝ (Fin 3)) =
    MulAction.orbitRel ℝˣ {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0} :=
  projectivizationSetoid_eq_orbitRel _ _

/-! ### The sphere as a quotient by the positive scalars -/

-- The positive scalars act properly as well.
example : ProperSMul (Units.posSubgroup ℝ) {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0} :=
  inferInstance

-- The orbit of `2 • v`, for a unit vector `v`, corresponds to `v`.
example (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((posSubgroupOrbitRelQuotientHomeomorphSphere (EuclideanSpace ℝ (Fin 3))
        (Quotient.mk _ ⟨(2 : ℝ) • (v : EuclideanSpace ℝ (Fin 3)), by
          simp [← norm_ne_zero_iff, norm_eq_of_mem_sphere v]⟩) :
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) = v := by
  simp [norm_smul, norm_eq_of_mem_sphere v, smul_smul]

-- Going to the sphere and back gives the identity.
example (q : MulAction.orbitRel.Quotient (Units.posSubgroup ℝ)
    {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}) :
    (posSubgroupOrbitRelQuotientHomeomorphSphere _).symm
      (posSubgroupOrbitRelQuotientHomeomorphSphere _ q) = q :=
  Homeomorph.symm_apply_apply _ q

-- Hence the orbit space of the positive scalars on `ℝ³ ∖ {0}` is compact.
example : CompactSpace (MulAction.orbitRel.Quotient (Units.posSubgroup ℝ)
    {x : EuclideanSpace ℝ (Fin 3) // x ≠ 0}) :=
  (posSubgroupOrbitRelQuotientHomeomorphSphere _).symm.compactSpace

end MathlibExtTest.Topology.Algebra.ProperAction.PuncturedSpace
