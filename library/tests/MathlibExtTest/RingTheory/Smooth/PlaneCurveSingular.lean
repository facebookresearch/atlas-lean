/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.PlaneCurveSingular

/-! Tests for `MathlibExt.RingTheory.Smooth.PlaneCurveSingular`. -/

namespace PlaneCurveSingularTest

open MvPolynomial

#check @eval_pderiv_ne_zero_or_of_isSmoothAt

/-- At a smooth rational point of the plane curve defined by a nonzero polynomial `f`, if `∂f/∂x`
vanishes then `∂f/∂y` does not. -/
example {k : Type} [Field k] {f : MvPolynomial (Fin 2) k} (hf : f ≠ 0) (p : Fin 2 → k)
    (q : Ideal (MvPolynomial (Fin 2) k ⧸ Ideal.span {f})) [q.IsPrime]
    (hq : q.comap (Ideal.Quotient.mk (Ideal.span {f})) =
      Ideal.span (Set.range fun i => X i - C (p i)))
    [Algebra.IsSmoothAt k q] (hx : eval p (pderiv 0 f) = 0) : eval p (pderiv 1 f) ≠ 0 :=
  (eval_pderiv_ne_zero_or_of_isSmoothAt hf p q hq).resolve_left (not_not.mpr hx)

end PlaneCurveSingularTest
