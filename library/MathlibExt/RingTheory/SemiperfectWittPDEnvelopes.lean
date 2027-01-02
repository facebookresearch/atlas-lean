/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.DividedPowers.Padic
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Perfection
public import Mathlib.RingTheory.WittVector.Compare

/-!
# The universal PD envelope of the original semiperfect Witt surjection

For a commutative ring $R$ of prime characteristic $p$, the Witt reduction
$W(R^\flat) \to R$ is surjective when $R$ is semiperfect. Its universal PD envelope is initial
among PD algebras under $W(R^\flat)$ whose PD ideal contains the image of the reduction kernel
and whose divided powers extend the canonical ones on $p\mathbb{Z}_p$. A residue identification
identifies the quotient by the PD ideal with $R$ compatibly with Witt reduction.

## References

* [P. Scholze and J. Weinstein, *Moduli of p-divisible groups*
  (§4.1, Proposition 4.1.3)][scholze-weinstein-moduli-v2] (not read; unverified).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.RingTheory.SemiperfectWittPDEnvelopes

open _root_.CategoryTheory _root_.CategoryTheory.Limits

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]

/-- The original inverse Frobenius limit, including every coefficient. -/
abbrev InversePerfection := Perfection R p

/-- The actual Witt coefficient ring in Fontaine's construction. -/
abbrev WittRing := WittVector p (InversePerfection p R)

/-- Semiperfectness is surjectivity of the actual Frobenius. -/
def IsSemiperfect : Prop := Function.Surjective (frobenius R p)

/-- The displayed original surjection W(R^flat) to R. -/
def reduction : WittRing p R →+* R :=
  (Perfection.coeff R p 0).comp WittVector.constantCoeff

/-- If $R$ is semiperfect of prime characteristic $p$, the reduction $W(R^\flat) \to R$ is
surjective. -/
public theorem reduction_surjective {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (hR : IsSemiperfect p R) : Function.Surjective (reduction p R) :=
  (Perfection.coeff_surjective hR 0).comp (WittVector.coeff_surjective (p := p) 0)

/-- The full original kernel; it is not replaced by a principal ideal. -/
def reductionIdeal : Ideal (WittRing p R) := RingHom.ker (reduction p R)

/-- The canonical Z_p coefficients through the native Witt-vector equivalence. -/
def padicScalars : PadicInt p →+* WittRing p R :=
  (WittVector.map (ZMod.castHom (dvd_refl p) (InversePerfection p R))).comp
    (WittVector.fromPadicInt p)

/-- A PD algebra under the actual Witt ring and its actual reduction kernel. -/
structure PDAlgebra where
  /-- The underlying commutative ring. -/
  ring : CommRingCat.{0}
  /-- The structure map from Witt coefficients. -/
  scalars : WittRing p R →+* ring
  /-- The ideal carrying the divided powers. -/
  ideal : Ideal ring
  /-- The divided powers on the distinguished ideal. -/
  dividedPowers : DividedPowers ideal
  /-- The Witt reduction kernel maps into the distinguished ideal. -/
  kernel_mem : (reductionIdeal p R).map scalars ≤ ideal
  /-- The scalar map from $\mathbb{Z}_p$ preserves divided powers on $(p)$. -/
  padicCompatible : DividedPowers.IsDPMorphism (PadicInt.dividedPowers p)
    dividedPowers (scalars.comp (padicScalars p R))

variable {p R}

/-- All maps preserve the original coefficients and every divided power. -/
@[ext] structure PDHom (A B : PDAlgebra p R) where
  /-- The underlying ring homomorphism. -/
  hom : A.ring →+* B.ring
  /-- The morphism commutes with the Witt scalar maps. -/
  scalars : hom.comp A.scalars = B.scalars
  /-- The underlying ring map preserves the distinguished ideals and their divided powers. -/
  dividedPowers : DividedPowers.IsDPMorphism A.dividedPowers B.dividedPowers hom

/-- PD morphisms with equal underlying ring homomorphisms are equal. -/
add_decl_doc PDHom.ext

/-- Equality of PD morphisms is equivalent to equality of their underlying ring homomorphisms. -/
add_decl_doc PDHom.ext_iff

instance instCategoryPDAlgebra : Category (PDAlgebra p R) where
  Hom := PDHom
  id A :=
    { hom := RingHom.id A.ring
      scalars := RingHom.id_comp _
      dividedPowers := (DividedPowers.DPMorphism.id A.dividedPowers).isDPMorphism }
  comp f g :=
    { hom := g.hom.comp f.hom
      scalars := by rw [RingHom.comp_assoc, f.scalars, g.scalars]
      dividedPowers := g.dividedPowers.comp _ f.dividedPowers }
  id_comp f := by ext x; rfl
  comp_id f := by ext x; rfl
  assoc f g h := by ext x; rfl

variable (p R)

/-- The source universal PD hull, with universal maps on the complete PD category. -/
structure UniversalEnvelope where
  /-- The PD algebra under the Witt ring. -/
  algebra : PDAlgebra p R
  /-- Initiality among the compatible PD algebras. -/
  initial : IsInitial algebra

variable {p R}

/-- The unique original-coefficient-preserving map to any PD target. -/
def UniversalEnvelope.to (A : UniversalEnvelope p R) (B : PDAlgebra p R) :
    A.algebra ⟶ B := A.initial.to B

/-- The source hull map is unique, including its original scalar map. -/
theorem UniversalEnvelope.to_unique (A : UniversalEnvelope p R)
    (B : PDAlgebra p R) (f : A.algebra ⟶ B) : f = A.to B :=
  A.initial.hom_ext f (A.to B)

/-- The residue dictionary is fixed on every original Witt coefficient. -/
structure ResidueIdentification (A : UniversalEnvelope p R) where
  /-- The residue ring isomorphism. -/
  equiv : (A.algebra.ring ⧸ A.algebra.ideal) ≃+* R
  /-- The residue isomorphism sends each Witt coefficient to its reduction. -/
  coefficients : ∀ x : WittRing p R,
    equiv (Ideal.Quotient.mk A.algebra.ideal (A.algebra.scalars x)) = reduction p R x

end MathlibExt.RingTheory.SemiperfectWittPDEnvelopes
