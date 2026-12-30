/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.Gaussian

open Polynomial
open scoped Pointwise

variable {R : Type*} [CommRing R]

example : (0 : R[X]).IsGaussian := by simp [IsGaussian]

example : (1 : R[X]).IsGaussian := by simp [IsGaussian]

-- The scalar need not be regular.
example (r : R) : (C r).IsGaussian := by
  intro g
  refine le_antisymm (contentIdeal_mul_le_mul_contentIdeal _ _) ?_
  rw [contentIdeal_C, g.contentIdeal_def, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨a, ha, x, hx, rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp ha
  obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp hx
  change a * g.coeff n ∈ (C a * g).contentIdeal
  rw [← Polynomial.coeff_C_mul]
  exact coeff_mem_contentIdeal _ _

example [Subsingleton R] : IsGaussianRing R := by
  intro f g
  simp [Subsingleton.elim f 0]
