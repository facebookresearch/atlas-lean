/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.HyperplaneForms

open MathlibExt.OrbitSeries MvPolynomial

variable {p n : ℕ} [Fact p.Prime]

-- The defining equation vanishes at every point of the plane.
example (W : Plane p n) (v : Fin n → ZMod p) (hv : v ∈ W.val) : eval v W.equation = 0 :=
  (W.dvd_iff W.homogeneous).mp dvd_rfl v hv

-- This uses degree one, not an identification of all polynomials with functions.
example (i : Fin n) : form (LinearMap.proj i : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) = X i := by
  apply linear_ext (form_homogeneous _) (isHomogeneous_X _ _)
  intro v
  simp
