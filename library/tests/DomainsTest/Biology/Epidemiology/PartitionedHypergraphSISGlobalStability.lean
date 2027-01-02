/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PartitionedHypergraphSISGlobalStability

/-!
# A single vertex, one singleton edge and an empty category
-/

open Domains.Biology.Epidemiology.PartitionedHypergraphSIS
open Set Matrix Filter
open scoped Topology

-- Both responses are the identity, so the weighted matrix is [1]. Start at the upper face.
example : ∃ p : ℝ → Unit → ℝ, p 0 = 1 ∧
    IsIntegralCurveOn p (fun _ x i => max (x i) 0 * (1 - x i) - 2 * x i) (Ici 0) ∧
    Tendsto p atTop (𝓝 0) := by
  let I (b : Bool) : Matrix Unit (Fin b.toNat) ℝ := Matrix.of fun _ _ => 1
  have hM : (∑ b, derivWithin (id : ℝ → ℝ) (Ici 0) 0 • (I b * (I b)ᵀ)) = 1 := by
    have hderiv : derivWithin (id : ℝ → ℝ) (Ici 0) 0 = 1 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
    rw [Fintype.sum_bool]
    ext i j
    simp [I, Matrix.mul_apply, hderiv, Subsingleton.elim i j]
  have h := globalStability I (fun _ => id) (β := 1) (δ := 2)
    (fun _ _ _ => Or.inr rfl) (fun _ => mapsTo_id _) (fun _ => rfl)
    (fun _ => concaveOn_id (convex_Ici _)) (fun _ => contDiff_id.contDiffWithinAt)
    zero_lt_one zero_lt_two (by rw [hM, spectrum.one_eq, csSup_singleton]; norm_num)
    (x₀ := 1) ⟨fun _ => zero_le_one, le_rfl⟩
  obtain ⟨p, hp⟩ := h.1
  refine ⟨p, hp.1, ?_, h.2 p hp⟩
  simpa [I, Fintype.sum_bool, mulVec, dotProduct] using hp.2
