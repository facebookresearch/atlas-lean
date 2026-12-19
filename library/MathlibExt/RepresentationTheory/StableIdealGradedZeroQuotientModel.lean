/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.StableIdealGradedCoefficientFunctors
public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The degree-zero coefficient as the algebra quotient

The coefficient `I ^ 0 / I ^ 1` is canonically the quotient module `R / I`.
The equivalence sends a representative to its algebra value, takes the unit
to the class of one, and is natural under algebra maps carrying ideals into
ideals. As a functor of the ideal, it identifies the degree-zero coefficient
functor with the quotient-module functor. For a stable ideal it also intertwines
the induced actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK uR uS uG

namespace Representation.StableIdealPowerProducts

open CategoryTheory

variable (k : Type uK) [CommRing k] {R : Type uR} [CommRing R] [Algebra k R]
  (I : Ideal R)

/-- The zeroth ideal power is linearly equivalent to the algebra by its inclusion. -/
def powerZeroEquiv : powerSubmodule k I 0 ≃ₗ[k] R :=
  LinearEquiv.ofBijective (powerSubmodule k I 0).subtype
    ⟨Submodule.subtype_injective, by
      intro x
      exact ⟨⟨x, by change x ∈ I ^ 0; simp⟩, rfl⟩⟩

/-- The zeroth-power equivalence keeps the algebra value of each representative. -/
@[simp] theorem powerZeroEquiv_apply (x : powerSubmodule k I 0) :
    powerZeroEquiv k I x = (x : R) := rfl

private theorem zero_next_map :
    (nextSubmodule k I 0).map (powerZeroEquiv k I).toLinearMap = I.restrictScalars k := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (y : R) ∈ I
    change (y : R) ∈ I ^ 1 at hy
    simpa only [pow_one] using hy
  · intro hx
    let y : powerSubmodule k I 0 := ⟨x, by change x ∈ I ^ 0; simp⟩
    refine ⟨y, ?_, ?_⟩
    · change x ∈ I ^ 1
      simpa only [pow_one] using hx
    · rfl

/-- The degree-zero coefficient is the algebra quotient module `R / I`. -/
def gradedZeroEquiv : gradedPiece k I 0 ≃ₗ[k] R ⧸ I.restrictScalars k :=
  Submodule.Quotient.equiv (nextSubmodule k I 0) (I.restrictScalars k)
    (powerZeroEquiv k I) (by exact zero_next_map k I)

/-- The degree-zero equivalence sends a class to the class of its algebra representative. -/
@[simp] theorem gradedZeroEquiv_mk (x : powerSubmodule k I 0) :
    gradedZeroEquiv k I (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x : R) := rfl

/-- The degree-zero unit is carried to the class of one in the algebra quotient. -/
@[simp] theorem gradedZeroEquiv_one :
    gradedZeroEquiv k I (oneClass k I) = Submodule.Quotient.mk (1 : R) := rfl

/-- The scalar unit map becomes the class of the algebra map under the quotient model. -/
theorem gradedZeroEquiv_unitMap (r : k) :
    gradedZeroEquiv k I (unitMap k I r) = Submodule.Quotient.mk (algebraMap k R r) := by
  simp only [unitMap_apply, oneClass, ← Submodule.Quotient.mk_smul, gradedZeroEquiv_mk,
    powerOne, Algebra.smul_def, mul_one]

/-- The degree-zero quotient model is natural under an algebra coefficient map. -/
theorem gradedZeroEquiv_naturality {S : Type uS} [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (J : Ideal S) (hIJ : Ideal.map f.toRingHom I ≤ J) :
    (gradedZeroEquiv k J).toLinearMap.comp (gradedMap k f I J hIJ 0) =
      ((I.restrictScalars k).mapQ (J.restrictScalars k) f.toLinearMap
        (by intro x hx; exact hIJ (Ideal.mem_map_of_mem f.toRingHom hx))).comp
        (gradedZeroEquiv k I).toLinearMap := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  simp only [LinearMap.comp_apply, gradedMap_mk, gradedZeroEquiv_mk,
    Submodule.mapQ_apply, powerMap_val]

variable (R)

/-- The algebra quotient module as a functor of its ideal. -/
def quotientCoefficientFunctor : Ideal R ⥤ ModuleCat.{uR} k where
  obj I := ModuleCat.of k (R ⧸ I.restrictScalars k)
  map {I J} h := ModuleCat.ofHom
    (Submodule.factor (show I.restrictScalars k ≤ J.restrictScalars k from h.le))
  map_id I := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    rfl
  map_comp h h' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    rfl

/-- The degree-zero ideal-power coefficient functor is naturally the quotient-module functor. -/
def gradedZeroNatIso : gradedCoefficientFunctor k R 0 ≅ quotientCoefficientFunctor k R :=
  NatIso.ofComponents (fun I => (gradedZeroEquiv k I).toModuleIso) (by
    intro I J h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    rfl)

variable {R} {G : Type uG} [Monoid G]

/-- The quotient representation of the algebra by a stable ideal. -/
abbrev idealQuotientAction (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I) :
    Representation k G (R ⧸ I.restrictScalars k) :=
  (algebraAction α).quotient (I.restrictScalars k) (by
    intro g x hx
    change α g x ∈ I
    exact hI g hx)

/-- The degree-zero quotient model intertwines the induced algebra actions. -/
def gradedZeroActionEquiv (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
    (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I) :
    (gradedAction α I hI 0).Equiv (idealQuotientAction k α I hI) :=
  Representation.Equiv.mk (gradedZeroEquiv k I) (by
    intro g
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on x ?_
    intro x
    rfl)

end Representation.StableIdealPowerProducts
