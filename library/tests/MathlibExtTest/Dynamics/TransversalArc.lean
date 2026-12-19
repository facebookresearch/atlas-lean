/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.TransversalArc
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for transversal arcs

* The vertical segment `r ↦ (0, r)`, `0 < r < 1`, is a transversal arc for the constant horizontal
  field `(1, 0)` on the whole plane, and along it `(0, 1/4)` comes before `(0, 3/4)`.
* No horizontal segment `r ↦ (r, 0)` is a transversal arc for that field: the velocity is parallel
  to the field.
-/

open Set Topology MathlibExt.Dynamics
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

namespace MathlibExtTest.Dynamics.TransversalArc

/-- The constant horizontal field `(1, 0)`. -/
noncomputable abbrev horizontal : Plane → Plane := fun _ => EuclideanSpace.single 0 1

-- The derivative of `r ↦ r • v` is `v`.
theorem deriv_smul_const_vec (v : Plane) (r : ℝ) : deriv (fun t : ℝ => t • v) r = v := by
  simpa using ((hasDerivAt_id r).smul_const v).deriv

/-- The vertical segment `r ↦ (0, r)`, `0 < r < 1`, as a transversal arc for `horizontal`. -/
noncomputable def vertical : TransversalArc univ horizontal where
  I := Ioo 0 1
  isOpen_I := isOpen_Ioo
  ordConnected_I := ordConnected_Ioo
  nonempty_I := nonempty_Ioo.mpr zero_lt_one
  s := fun r => r • EuclideanSpace.single 1 1
  contDiffOn_s := (contDiff_id.smul contDiff_const).contDiffOn
  isEmbedding_s := by
    have hleft : Function.LeftInverse (fun w : Plane => w 1)
        (fun r : ℝ => r • (EuclideanSpace.single 1 1 : Plane)) := fun r => by simp
    have hemb : IsEmbedding (fun r : ℝ => r • (EuclideanSpace.single 1 1 : Plane)) :=
      hleft.isEmbedding (by fun_prop) (by fun_prop)
    exact hemb.comp IsEmbedding.subtypeVal
  deriv_s_ne_zero := fun r _ => by
    rw [deriv_smul_const_vec]
    simp
  image_s_subset := subset_univ _
  transversal := fun r _ => by
    rw [deriv_smul_const_vec]
    simp

example : vertical.Precedes (vertical.s (1 / 4)) (vertical.s (3 / 4)) :=
  (vertical.precedes_apply_iff (by norm_num [vertical]) (by norm_num [vertical])).mpr
    (by norm_num)

example (γ : TransversalArc univ horizontal)
    (h : γ.s = fun r => r • (EuclideanSpace.single 0 1 : Plane)) : False := by
  obtain ⟨r, hr⟩ := γ.nonempty_I
  have ht := γ.transversal r hr
  rw [h, deriv_smul_const_vec] at ht
  simp at ht

end MathlibExtTest.Dynamics.TransversalArc
