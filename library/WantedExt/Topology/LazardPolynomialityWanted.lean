/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.FormalGroup.LazardRing
public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Lazard polynomiality

The universal law and its classification are proved in the coefficient-ring module.
The separate polynomiality theorem is recorded here as deferred. See M. Lazard,
*Sur les groupes de Lie formels à un paramètre* (1955), pp. 251–274.
-/

@[expose] public section

namespace LazardRing

/-- The image of the integral weight-`k` coefficient polynomials in the relation ring.
This definition alone makes no assertion that the images form a direct-sum grading. -/
noncomputable def weightPiece (k : ℕ) : Set Ring :=
  (Ideal.Quotient.mk relationIdeal) ''
    {p : CoeffRing | MvPolynomial.IsWeightedHomogeneous weight p k}

/-- There exists an integral algebra equivalence from the polynomial ring with one variable
of each weight `1, 2, …` to the Lazard ring. For every `k`, it maps the homogeneous polynomials
of weight `k` onto `weightPiece k`: a polynomial has weight `k` exactly when its image belongs
to that piece. Variable `n` has weight `n + 1`; the equivalence need not be canonical. -/
theorem_wanted gradedPolynomiality :
  ∃ e : MvPolynomial ℕ ℤ ≃ₐ[ℤ] Ring,
    ∀ (k : ℕ) (p : MvPolynomial ℕ ℤ),
      MvPolynomial.IsWeightedHomogeneous (fun n : ℕ => n + 1) p k ↔ e p ∈ weightPiece k

end LazardRing
