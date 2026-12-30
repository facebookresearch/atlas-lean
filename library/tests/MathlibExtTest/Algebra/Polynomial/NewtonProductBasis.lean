/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Defs
import MathlibExt.Algebra.Polynomial.NewtonProductBasis
import MathlibExt.LinearAlgebra.Matrix.GaussianNewtonTransition

/-! # Geometric and repeated Newton nodes -/

open Polynomial

namespace NewtonFamily

variable {A : Type*} [CommRing A]

/-- Geometric nodes recover the products used in the Gaussian Newton transition matrix. -/
theorem term_geometric (q c : A) (k : ℕ) :
    term (fun j => c * q ^ j) k = Matrix.geometricNewton q c k := rfl

-- A repeated node gives the shifted powers even in a ring with zero divisors.
example (p : (ZMod 4)[X]) : ∃! l : ℕ →₀ ZMod 4,
    Finsupp.linearCombination (ZMod 4) (fun k : ℕ => (X - C 2) ^ k) l = p := by
  have h : term (fun _ => (2 : ZMod 4)) = fun k => (X - C 2) ^ k := by
    funext k
    simp [term, Lagrange.nodal_eq]
  rw [← h]
  exact (basis_and_expansion _).2.2 p

-- The basis statement includes the zero ring.
example (a : ℕ → ZMod 1) : ∃ b : Module.Basis ℕ (ZMod 1) (ZMod 1)[X], ∀ k, b k = term a k :=
  (basis_and_expansion a).2.1

end NewtonFamily
