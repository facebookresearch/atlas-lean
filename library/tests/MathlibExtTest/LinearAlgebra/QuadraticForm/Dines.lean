/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.QuadraticForm.Dines
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open Set

private abbrev P : QuadraticForm ℝ (ℝ × ℝ) :=
  QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ)

private abbrev Q : QuadraticForm ℝ (ℝ × ℝ) :=
  QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

-- In the image of (x²,xy), the horizontal slice at height one is the open ray a > 0.
-- Thus the cone is convex but not closed; (0,1) is a missing boundary point.
example :
    let S := range fun z : ℝ × ℝ ↦ (P z, Q z)
    Convex ℝ S ∧ (0 : ℝ × ℝ) ∈ S ∧ ¬ IsClosed S := by
  intro S
  refine ⟨P.convex_jointRange Q, (P.jointRangeCone Q).zero_mem, ?_⟩
  have slice : (fun a : ℝ ↦ (a, (1 : ℝ))) ⁻¹' S = Ioi 0 := by
    ext a; constructor
    · rintro ⟨⟨x, y⟩, e⟩
      have e₁ : x * x = a := congrArg Prod.fst e
      have e₂ : x * y = 1 := congrArg Prod.snd e
      have nz : x ≠ 0 := by rintro rfl; norm_num at e₂
      exact e₁ ▸ mul_self_pos.mpr nz
    · intro ha
      have pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      refine ⟨(Real.sqrt a, (Real.sqrt a)⁻¹), Prod.ext ?_ ?_⟩
      · exact Real.mul_self_sqrt (le_of_lt ha)
      · exact mul_inv_cancel₀ pos.ne'
  intro closed
  have h := closed.preimage (f := fun a : ℝ ↦ (a, (1 : ℝ))) (by fun_prop)
  rw [slice] at h
  have e := h.closure_eq
  rw [closure_Ioi] at e
  have impossible : (0 : ℝ) ∈ Ioi 0 := by rw [← e]; exact le_rfl
  exact (lt_irrefl (0 : ℝ)) impossible

-- A nontrivial positive combination obtained directly from the bundled cone API.
example {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : QuadraticForm ℝ E) (x y : E) :
    ∃ z, A z = 2 * A x + 3 * A y ∧ B z = 2 * B x + 3 * B y := by
  let K := A.jointRangeCone B
  have hx : (A x, B x) ∈ K := ⟨x, rfl⟩
  have hy : (A y, B y) ∈ K := ⟨y, rfl⟩
  have h := K.add_mem (PointedCone.smul_mem K (by norm_num : (0 : ℝ) ≤ 2) hx)
    (PointedCone.smul_mem K (by norm_num : (0 : ℝ) ≤ 3) hy)
  obtain ⟨z, eq⟩ := h
  exact ⟨z, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
