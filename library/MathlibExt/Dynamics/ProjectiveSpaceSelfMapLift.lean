/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous lifts of holomorphic self-maps of projective space

A holomorphic self-map of `ℙᵏ` of degree `d` is given by a tuple `P` of homogeneous polynomials of
degree `d` in `k + 1` variables without common zeros other than `0`. `liftMap P` is the polynomial
map of `ℂᵏ⁺¹` that `P` defines, and `IsHolomorphicSelfMapLift P d` says that `P` is such a lift.
These definitions were moved unchanged out of
`WantedExt/Dynamics/RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted.lean`, so that
proved libraries can use them.

Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables
Problem List, arXiv:math/9509202 (1995), Problems 68 and 70. UnsolvedMath records UM-00800269 and
UM-00800271, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted

/-- The polynomial map `ℂᵏ⁺¹ → ℂᵏ⁺¹` given by a tuple `P` of polynomials (the `ℙᵏ` version of
`OpenConjectures.Analysis.SCVProjectivePlaneRepellingFixedPoint.liftMap`). -/
noncomputable def liftMap {k : ℕ} (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ)
    (x : Fin (k + 1) → ℂ) : Fin (k + 1) → ℂ :=
  fun i => MvPolynomial.eval x (P i)

/-- `P` is a homogeneous lift of degree `d` of a holomorphic self-map of `ℙᵏ`: its components are
homogeneous of degree `d` and have no common zero other than `0`. -/
def IsHolomorphicSelfMapLift {k : ℕ} (P : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℂ) (d : ℕ) :
    Prop :=
  (∀ i, (P i).IsHomogeneous d) ∧ ∀ x : Fin (k + 1) → ℂ, liftMap P x = 0 → x = 0

end MathlibExt.Dynamics.RepellingPeriodicPointsProjectiveSpaceAMR119Problem0065Wanted
