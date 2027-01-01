/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.GridBasis

open MathlibExt.OrbitSeries

-- A coordinate of bound one is allowed when its value is already a scalar.
example {A : Type*} [CommRing A] (a v : A)
    (h : v ∈ boxSpan A (fun _ : Unit => 1) (fun _ => a)) :
    v * a ∈ boxSpan A (fun _ : Unit => 1) (fun _ => a) := by
  exact box_mul (by simp) (fun _ => ⟨a, 0, by simp, by simp⟩) h ()

-- The empty product has total degree zero.
example : (∑ e, (boxDegree (fun _ : Fin 0 => 2) e : ℚ)) = 0 := by
  rw [box_degree_sum]
  simp
