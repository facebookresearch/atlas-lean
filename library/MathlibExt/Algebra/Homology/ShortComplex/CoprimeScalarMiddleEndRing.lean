/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarMiddleComposition

/-!
# Endomorphism rings read from a coprime exact row's middle object

Every original middle endomorphism has a unique full exact-row extension.
Native End.addEquiv retains the wrapped endomorphism types and their reversed
composition convention. Middle readout therefore gives an endomorphism-ring
equivalence from actual exactness and coprime endpoint data.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} (n m a b : ℤ) (hS : S.ShortExact)
variable (hn : n • 𝟙 S.X₁ = 0) (hm : m • 𝟙 S.X₃ = 0)

include hS hn hm in
/-- Native wrapped End types give the original middle endomorphism-ring equivalence. -/
def coprimeMiddleEndRingEquiv (hbez : a * n + b * m = 1) : End S ≃+* End S.X₂ where
  toEquiv := ((End.addEquiv (X := S)).trans
    ((coprimeMiddleHomAddEquiv n m a b hS hS hn hm hbez).trans
      (End.addEquiv (X := S.X₂)).symm)).toEquiv
  map_add' φ ψ := by
    apply End.ext
    rfl
  map_mul' φ ψ := by
    apply End.ext
    rfl

/-- Ring readout retains the actual middle component inside its native End wrapper. -/
@[simp] theorem coprimeMiddleEndRingEquiv_apply (hbez : a * n + b * m = 1)
    (φ : End S) :
    coprimeMiddleEndRingEquiv n m a b hS hn hm hbez φ = End.of φ.asHom.τ₂ := rfl

/-- The inverse ring readout wraps the actual exact middle extension. -/
@[simp] theorem coprimeMiddleEndRingEquiv_symm_apply (hbez : a * n + b * m = 1)
    (β : End S.X₂) :
    (coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm β =
      End.of (coprimeMiddleRowHom n m a b hS hS hn hm hbez β.asHom) := rfl

/-- Unwrapped inverse ring readout preserves original categorical composition order. -/
@[reassoc] theorem coprimeMiddleEndRingEquiv_symm_comp (hbez : a * n + b * m = 1)
    (β γ : S.X₂ ⟶ S.X₂) :
    ((coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm
        (End.of (β ≫ γ))).asHom =
      ((coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm (End.of β)).asHom ≫
        ((coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm (End.of γ)).asHom :=
  coprimeMiddleRowHom_comp n m a b hS hS hS hn hn hm hm hbez β γ

/-- The native identity wrapper is retained by inverse endomorphism-ring readout. -/
@[simp] theorem coprimeMiddleEndRingEquiv_symm_id (hbez : a * n + b * m = 1) :
    (coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm (End.of (𝟙 S.X₂)) =
      End.of (𝟙 S) := by
  apply End.ext
  exact coprimeMiddleRowHom_id n m a b hS hn hm hbez

/-- Integer coefficient actions are retained by inverse wrapped ring readout. -/
@[simp] theorem coprimeMiddleEndRingEquiv_symm_zsmul (hbez : a * n + b * m = 1)
    (z : ℤ) (β : End S.X₂) :
    (coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm (z • β) =
      z • (coprimeMiddleEndRingEquiv n m a b hS hn hm hbez).symm β := by
  apply End.ext
  simpa only [coprimeMiddleEndRingEquiv_symm_apply, End.smul_asHom] using
    coprimeMiddleRowHom_zsmul n m a b hS hS hn hm hbez z β.asHom

end CategoryTheory.ShortComplex
