/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.PlaneCurveJacobianConverse

/-! Tests for `MathlibExt.RingTheory.Smooth.PlaneCurveJacobianConverse`. -/

namespace PlaneCurveJacobianConverseTest

open MvPolynomial

#check @MvPolynomial.pderiv_notMem_or_of_isSmoothAt

/-- At a smooth point of a plane curve that is nonzero in every fibre, one of the partial
derivatives does not lie in `q`. -/
example {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (hf : ∀ (P : Ideal A) [P.IsPrime], map (algebraMap A P.ResidueField) f ≠ 0)
    (q : Ideal (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})) [q.IsPrime] [Algebra.IsSmoothAt A q] :
    ¬ (Ideal.Quotient.mk (Ideal.span {f}) (pderiv 0 f) ∈ q ∧
      Ideal.Quotient.mk (Ideal.span {f}) (pderiv 1 f) ∈ q) := by
  rintro ⟨h0, h1⟩
  rcases pderiv_notMem_or_of_isSmoothAt f hf q with h | h
  · exact h h0
  · exact h h1

end PlaneCurveJacobianConverseTest
