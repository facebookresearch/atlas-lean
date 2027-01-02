/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SolidTorusKnot

/-! Tests of strict restriction, relative uniqueness and sign on embedded boundary cables. -/

noncomputable section

open SolidTorusKnot ContinuousMap Set

namespace SolidTorusKnotTest

local notation "winding" => AddCircle.circleMapDegree

local notation "𝕋" => UnitAddCircle
local notation "𝔻" => Metric.closedBall (0 : ℂ) 1
private abbrev wrap : C(ℝ, 𝕋) := ⟨(↑), continuous_quotient_mk'⟩

-- The meridional circle has zero longitudinal winding. A prescribed real phase need
-- not be constant, and its strict extensions can have *any* degree on the core.
example (u : C(𝕋, ℝ)) (k : ℤ) (c : 𝔻) : ∃ F : C(𝕋 × 𝔻, 𝕋),
    F.comp (cable 0) = wrap.comp u ∧ winding (F.comp (core c)) = k := by
  let _ : ContractibleSpace 𝔻 := Metric.contractibleSpace_closedBall (by norm_num)
  apply (extension_degree _ _ (cable_closed 0) c k).mpr; rw [cable_winding, mul_zero]
  obtain ⟨U, hU⟩ := u.exists_extension (cable_closed 0)
  have hz := (extends_iff (cable 0) (wrap.comp u) (cable_closed 0)).mp
    ⟨wrap.comp U, by ext x; exact congrArg wrap (DFunLike.congr_fun hU x)⟩
  simpa only [cable_winding, zero_dvd_iff] using hz

-- Longitude -2 extends degree 6 with core degree -3, not +3.
example (c : 𝔻) : let j := cable (-2); let f := fst.comp (cable 6)
    (∃ F : C(𝕋 × 𝔻, 𝕋), F.comp j = f ∧ winding (F.comp (core c)) = -3) ∧
    ¬ ∃ F : C(𝕋 × 𝔻, 𝕋), F.comp j = f ∧ winding (F.comp (core c)) = 3 := by
  let _ : ContractibleSpace 𝔻 := Metric.contractibleSpace_closedBall (by norm_num)
  dsimp only; rw [extension_degree _ _ (cable_closed _) c (-3),
    extension_degree _ _ (cable_closed _) c 3, cable_winding]
  rw [cable_winding]; decide

-- Winding -1 really gives a strict retract; even winding does not.
example : (∃ r : C(𝕋 × 𝔻, range (cable (-1))), ∀ x : range (cable (-1)), r x.val = x) ∧
    ¬ ∃ r : C(𝕋 × 𝔻, range (cable 2)), ∀ x : range (cable 2), r x.val = x := by
  rw [cable_retract, cable_retract]; decide

-- At nonzero winding, agreement on the knot already forces a homotopy fixed on it.
example {D : Type*} [TopologicalSpace D] [ContractibleSpace D] [NormalSpace (𝕋 × D)]
    (j : C(𝕋, 𝕋 × D)) (hj : Topology.IsClosedEmbedding j) (hd : winding (fst.comp j) ≠ 0)
    (F G : C(𝕋 × D, 𝕋)) (h : F.comp j = G.comp j) (c : D) : F.HomotopicRel G (range j) := by
  apply (relative_iff j F G h c).mpr
  have l := (extension_degree j _ hj c _).mp ⟨F, rfl, rfl⟩
  have r := (extension_degree j _ hj c _).mp ⟨G, h.symm, rfl⟩
  exact mul_right_cancel₀ hd (l.symm.trans r)

end SolidTorusKnotTest
