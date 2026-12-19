/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialComplex.IntegerLineCohomology

/-! # Tests of the orientation and the edge-sum isomorphism -/

open CategoryTheory Limits AlgebraicTopology.IntegerLine

-- A vertex mass contributes opposite signs on its two incident edges, even across zero.
example : coboundary ℤ (Finsupp.single 0 1) (-1) = 1 ∧
    coboundary ℤ (Finsupp.single 0 1) 0 = -1 ∧ coboundary ℤ (Finsupp.single 0 1) 1 = 0 := by
  norm_num [coboundary_apply, Finsupp.single_apply]

universe u

-- The coefficient placed on one edge represents that element of H¹, wherever the edge lies.
example (G : Type u) [AddCommGroup G] (i : ℤ) (v : G) :
    ∃ z : (cochains G).cycles 1, (cochains G).iCycles 1 z = (Finsupp.single i v : ℤ →₀ G) ∧
      (cohomologyOneIso G).hom ((cochains G).homologyπ 1 z) = v := by
  let K := cochains G
  let b : K.X 1 := Finsupp.single i v
  have hzero : K.d 1 2 = 0 := (isZero_zero _).eq_of_tgt ..
  let S := K.sc 1
  have hg : S.g = 0 := by
    change K.d 1 ((ComplexShape.up ℕ).next 1) = 0
    rw [CochainComplex.next]
    exact hzero
  have hb : S.g b = 0 := by rw [hg]; rfl
  let z := S.abCyclesIso.inv ⟨b, hb⟩
  have hz : K.iCycles 1 z = b := S.abCyclesIso_inv_apply_iCycles ⟨b, hb⟩
  refine ⟨z, hz, ?_⟩
  have h := ConcreteCategory.congr_hom (cohomologyOneIso_on_cycles G) z
  change (cohomologyOneIso G).hom (K.homologyπ 1 z) = Finsupp.degree (K.iCycles 1 z) at h
  rw [hz] at h
  exact h.trans (Finsupp.degree_single i v)
