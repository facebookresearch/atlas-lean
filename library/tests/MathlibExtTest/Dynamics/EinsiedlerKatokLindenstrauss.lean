/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open MetaMathlibExt (distToNearestInt)
open MathlibExt.Dynamics.EinsiedlerKatokLindenstraussWanted.Dynamics.EinsiedlerKatokLindenstrauss

namespace MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss

-- The set of exceptions to Littlewood's conjecture has Hausdorff dimension zero.
example : dimH {(α, β) : ℝ × ℝ | Filter.atTop.liminf
    (fun n : ℕ ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) > 0} = 0 :=
  einsiedler_katok_lindenstrauss

-- So some pair satisfies the conjecture: the plane has dimension two.
example : ∃ α β : ℝ, Filter.atTop.liminf
    (fun n : ℕ ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) ≤ 0 := by
  by_contra! h
  have h1 : {(α, β) : ℝ × ℝ | Filter.atTop.liminf
      (fun n : ℕ ↦ n * distToNearestInt (n * α) * distToNearestInt (n * β)) > 0} = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ h p.1 p.2
  have h2 := einsiedler_katok_lindenstrauss
  rw [h1, Real.dimH_univ_eq_finrank] at h2
  simp at h2

/--
info: 'MathlibExt.Dynamics.EinsiedlerKatokLindenstraussWanted.Dynamics.EinsiedlerKatokLindenstrauss.einsiedler_katok_lindenstrauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms einsiedler_katok_lindenstrauss

end MathlibExtTest.Dynamics.EinsiedlerKatokLindenstrauss
