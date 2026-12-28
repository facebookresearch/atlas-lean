/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.PlanarShearingSheet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar shearing sheet checks

The background shear solves the equations for every slope. A time-dependent flow tests
advection in both directions. A compressible flow isolates the divergence constraint.
-/

open EarthScience MetaMathlibExt Set

namespace PhyslibExtTest.EarthScience.PlanarShearingSheet

private lemma axis (z : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => (z + s • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) j)
      ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
    ((hasDerivAt_id' (0 : ℝ)).mul_const
      ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)).const_add (z j)

private lemma sheet_partial (z : Fin 3 → ℝ) (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) {a : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (z + s • Pi.single i (1 : ℝ))) a 0) :
    partialDeriv f i z = a :=
  h.deriv

-- The background flow already contains the entire shear, including the case q = 0.
example (Ω q : ℝ) (hΩ : 0 < Ω) :
    IsPlanarShearingSheet (Ioi 0) Ω q (fun _ => 0) (fun z => -(q * Ω) * z 0) (fun _ => 0) := by
  refine ⟨isOpen_Ioi, ordConnected_Ioi, hΩ, contDiffOn_const, ?_, contDiffOn_const, ?_⟩
  · fun_prop
  intro z _
  have hv (i : Fin 3) := sheet_partial z i (fun w => -(q * Ω) * w 0)
    ((axis z i 0).const_mul (-(q * Ω)))
  have hc (i : Fin 3) : partialDeriv (fun _ => 0) i z = 0 := by simp [partialDeriv]
  simp only [hv, hc]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Pi.single_apply]
  ring

-- Keplerian shear with Ω = 6. Both velocity components depend on x, y and t.
-- The material accelerations are 4 - 48 x + 12 t and 1 - 48 y - 54 t.
example :
    IsPlanarShearingSheet univ 6 (3 / 2)
      (fun z => 2 * z 0 + 4 * z 1 + 4 * z 2)
      (fun z => -13 * z 0 - 2 * z 1 + z 2)
      (fun z => -24 * z 0 * z 1 - 4 * z 0 + (6 * z 2 - 1) * z 1) := by
  refine ⟨isOpen_univ, ordConnected_univ, by norm_num, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · fun_prop
  intro z _
  have hu (i : Fin 3) := sheet_partial z i (fun w => 2 * w 0 + 4 * w 1 + 4 * w 2)
    ((((axis z i 0).const_mul 2).fun_add ((axis z i 1).const_mul 4)).fun_add
      ((axis z i 2).const_mul 4))
  have hv (i : Fin 3) := sheet_partial z i (fun w => -13 * w 0 - 2 * w 1 + w 2)
    ((((axis z i 0).const_mul (-13)).fun_sub ((axis z i 1).const_mul 2)).fun_add (axis z i 2))
  have hp (i : Fin 3) := sheet_partial z i
    (fun w => -24 * w 0 * w 1 - 4 * w 0 + (6 * w 2 - 1) * w 1)
    (((((axis z i 0).const_mul (-24)).fun_mul (axis z i 1)).fun_sub
      ((axis z i 0).const_mul 4)).fun_add
        ((((axis z i 2).const_mul 6).sub_const 1).fun_mul (axis z i 1)))
  simp only [hu, hv, hp]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Pi.single_apply] <;> ring

-- At Ω = 2 and q = 3/2 the two momentum balances reduce to 20 x = 20 x and 0 = 0.
-- The divergence is 2, so momentum balance alone would accept this flow.
example :
    ¬ IsPlanarShearingSheet univ 2 (3 / 2)
      (fun z => 2 * z 0) (fun z => -4 * z 0) (fun z => -4 * z 0 ^ 2) := by
  intro h
  have hdiv := (h.2.2.2.2.2.2 0 (mem_univ _)).2.2
  have hu := sheet_partial 0 0 (fun w => 2 * w 0) ((axis 0 0 0).const_mul 2)
  have hv := sheet_partial 0 1 (fun w => -4 * w 0) ((axis 0 1 0).const_mul (-4))
  rw [hu, hv] at hdiv
  norm_num [Pi.single_apply] at hdiv

end PhyslibExtTest.EarthScience.PlanarShearingSheet
