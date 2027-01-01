/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MarkedCurveStabilization

import MathlibExt.AlgebraicGeometry.SmoothReducedSource
import Mathlib.Tactic

/-!
# Nodal curves are reduced

This file proves that a nodal curve over a field (`MarkedCurveStabilization.IsNodal`) is a reduced
scheme.

## Main results

* `MathlibExt.AlgebraicGeometry.MarkedCurveStabilization.IsNodal.isReduced`
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.MarkedCurveStabilization

variable {k : Type u} [Field k]

/-- The coordinate ring of the standard node is reduced. -/
private theorem isReduced_nodeRing : _root_.IsReduced (NodeRing k) := by
  rw [← Ideal.isRadical_iff_quotient_reduced, ← isRadical_iff_span_singleton]
  have h0 : Prime (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := MvPolynomial.prime_X
  have h1 : Prime (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) := MvPolynomial.prime_X
  intro n a ha
  obtain ⟨b, rfl⟩ := h0.dvd_of_dvd_pow ((dvd_mul_right _ _).trans ha)
  have h2 := h1.dvd_of_dvd_pow ((dvd_mul_left _ _).trans ha)
  refine mul_dvd_mul_left _ ((h1.dvd_or_dvd h2).resolve_left fun h ↦ ?_)
  exact absurd (MvPolynomial.X_dvd_X.mp h) (by decide)

/-- A nodal curve over a field is reduced. -/
theorem IsNodal.isReduced {C : Over (Spec (.of k))} (h : IsNodal C) : IsReduced C.left := by
  have hN : IsReduced (nodeCurve k).left := by
    have := isReduced_nodeRing (k := k)
    exact inferInstanceAs (IsReduced (Spec (.of (NodeRing k))))
  have hL : IsLocallyNoetherian (nodeCurve k).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (NodeRing k))))
  have (x : C.left) : _root_.IsReduced (C.left.presheaf.stalk x) := by
    obtain ⟨V, a, v, f, ha, hf, rfl, -⟩ := h x
    have : IsReduced V := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian f
    -- the stalk map of an étale morphism is faithfully flat, hence injective
    have hflat : (a.stalkMap v).hom.FaithfullyFlat := by
      algebraize [(a.stalkMap v).hom]
      exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap a v) (a.toLRSHom.prop v)
    exact isReduced_of_injective (a.stalkMap v).hom hflat.injective
  exact isReduced_of_isReduced_stalk _

end MathlibExt.AlgebraicGeometry.MarkedCurveStabilization
