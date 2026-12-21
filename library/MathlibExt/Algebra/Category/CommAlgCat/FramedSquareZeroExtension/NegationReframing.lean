/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Negation

/-!
# Negation and coefficient reframing

An S-linear coefficient equivalence preserves additive inverse. Hence changing the kernel
framing and applying framed negation commute, with the extending algebra, projection and
canonical kernel action retained.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat
namespace FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M N : ModuleCat.{u} ↥S}

/-- Framed negation commutes with an actual coefficient framing equivalence. -/
theorem reframe_neg (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : (e.reframe α).neg = e.neg.reframe α := by
  change (e.reframe α).reframe (N := N) (LinearEquiv.neg ↥S) =
    (e.reframe (N := M) (LinearEquiv.neg ↥S)).reframe α
  exact (reframe_neg_comm e α).symm

/-- The negated reframing has the coefficient value obtained by negating before applying α. -/
theorem neg_reframe_kerIso (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (x : ↥e.ker) :
    (e.reframe α).neg.kerIso x = α (-(e.kerIso x)) := by
  change -(α (e.kerIso x)) = α (-(e.kerIso x))
  exact (α.map_neg (e.kerIso x)).symm

/-- Negation and coefficient reframing retain projection- and framing-preserving equivalence. -/
theorem Equiv.neg_reframe (α : M.carrier ≃ₗ[↥S] N.carrier)
    {e₁ e₂ : FramedSquareZeroExtension S M} (h : Equiv e₁ e₂) :
    Equiv (e₁.reframe α).neg (e₂.neg.reframe α) := by
  rw [reframe_neg]
  exact Equiv.reframe α (Equiv.neg h)

end FramedSquareZeroExtension
end CommAlgCat
