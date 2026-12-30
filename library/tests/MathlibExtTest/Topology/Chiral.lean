/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Chiral
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace MathlibExtTest.Topology.Chiral

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open MathlibExt.Topology.ChiralWanted.KnotTheory

-- A chiral knot must leave the plane of reflection.
example : ∃ K : Knot, K.Chiral ∧ ∃ t, K.curve t 2 ≠ 0 := by
  obtain ⟨K, hK⟩ := exists_chiral_knot
  refine ⟨K, hK, ?_⟩
  by_contra! hplane
  let H : AmbientIsotopy :=
    ⟨fun _ => id, fun _ => id, contDiff_snd, contDiff_snd, fun _ _ => rfl,
      fun _ _ => rfl, rfl⟩
  let σ : CircleReparam :=
    ⟨id, id, contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, strictMono_id⟩
  apply hK
  refine ⟨H, σ, fun t => ?_⟩
  change K.curve t = reflectZ (K.curve t)
  ext i
  by_cases hi : i = 2
  · subst i
    change K.curve t 2 = -(K.curve t 2)
    rw [hplane t, neg_zero]
  · simp [reflectZ, hi]

end MathlibExtTest.Topology.Chiral
